#!/usr/bin/env python3
"""Sample one-shot answers from a model and grade them here: a cheap first look at which items a
model can pass at all, before any training run.

  tools/sample.py --model qwen3.5:4b --items 12 --samples 8 --out outputs/qwen.jsonl
  tools/spread.py outputs/qwen.jsonl

It asks an OpenAI-compatible endpoint (default: Ollama on this machine) for one reply per sample,
with the episode's own opening prompt and a single attempt, and grades the reply's Lean file with
the package's grader (`local.verify`: macOS sandbox, both judges). No container, no feedback
turns, no tools: a floor on what a full episode would score, not the same number.

Each graded sample is appended to --out at once; a rerun continues where it stopped.
"""
import argparse, json, os, sys, time, urllib.request

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from formal_agent_bench.item import load_items
from formal_agent_bench.local import verify
from formal_agent_bench.prompt import extract_lean, task_prompt


def ask(base_url, model, prompt, temperature, max_tokens, timeout):
    body = json.dumps({"model": model, "messages": [{"role": "user", "content": prompt}],
                       "temperature": temperature, "max_tokens": max_tokens}).encode()
    request = urllib.request.Request(base_url.rstrip("/") + "/chat/completions", data=body,
                                     headers={"Content-Type": "application/json",
                                              "Authorization": "Bearer " + os.environ.get("OPENAI_API_KEY", "none")})
    with urllib.request.urlopen(request, timeout=timeout) as response:
        reply = json.load(response)
    choice = reply["choices"][0]
    return choice["message"].get("content") or "", choice.get("finish_reason")


def pick(items, n):
    """`n` items, half true and half false, in public-id order (ids are hashes, so that order
    favours nothing)."""
    items = sorted(items, key=lambda i: i.public_id)
    if not n or n >= len(items):
        return items
    true = [i for i in items if i.verdict == "proved"][: (n + 1) // 2]
    false = [i for i in items if i.verdict == "refuted"][: n // 2]
    return sorted(true + false, key=lambda i: i.public_id)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--model", required=True)
    ap.add_argument("--base-url", default="http://localhost:11434/v1")
    ap.add_argument("--items", type=int, default=0, help="how many items (default: all)")
    ap.add_argument("--partition", default="all", choices=["all", "train", "eval", "preview"])
    ap.add_argument("--samples", type=int, default=8)
    ap.add_argument("--temperature", type=float, default=0.8)
    ap.add_argument("--max-tokens", type=int, default=4096)
    ap.add_argument("--timeout", type=int, default=900, help="seconds to wait for one reply")
    ap.add_argument("--out", required=True)
    a = ap.parse_args(argv)

    done = set()
    if os.path.exists(a.out):
        with open(a.out, encoding="utf-8") as f:
            done = {(r["item"], r["sample"]) for r in map(json.loads, f)}
    os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
    for item in pick(load_items(partition=a.partition), a.items):
        for sample in range(a.samples):
            if (item.public_id, sample) in done:
                continue
            row = {"item": item.public_id, "family": item.public_family, "partition": item.partition,
                   "sample": sample, "model": a.model}
            t0 = time.monotonic()
            try:
                reply, finish = ask(a.base_url, a.model, task_prompt(item, 1), a.temperature,
                                    a.max_tokens, a.timeout)
            except Exception as e:  # the endpoint's failure, not the model's answer
                row.update(reward=0.0, errored=True, code=None, detail=f"{type(e).__name__}: {e}"[:300])
            else:
                text = extract_lean(reply)
                result = verify(item, text if text is not None else "")
                if result.infra_error:
                    row["detail"] = result.detail[:400]
                row.update(reward=result.reward, errored=result.infra_error, code=result.code,
                           checker_code=result.checker_code, timeout=result.checker_code == "F13",
                           no_answer=text is None, truncated=finish == "length",
                           reply_chars=len(reply), submission=text or "")
            row["seconds"] = round(time.monotonic() - t0, 1)
            with open(a.out, "a", encoding="utf-8") as f:
                f.write(json.dumps(row, ensure_ascii=False) + "\n")
            print(f"{item.public_id} #{sample} {row.get('code')} {row['seconds']}s"
                  + (" (no answer)" if row.get("no_answer") else "")
                  + (" (cut off)" if row.get("truncated") else ""), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
