"""A scripted OpenAI-compatible chat endpoint: the Nth request gets the Nth reply.

It stands in for a model in end-to-end runs, so a rollout's outcome is known in advance.
"""
import json, threading, time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer


class ScriptedModel:
    def __init__(self, replies, port=0):
        self.replies, self.requests = list(replies), []
        model = self

        class Handler(BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def send_json(self, body):
                data = json.dumps(body).encode()
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                self.wfile.write(data)

            def do_GET(self):
                self.send_json({"object": "list", "data": [{"id": "stub", "object": "model"}]})

            def do_POST(self):
                request = json.loads(self.rfile.read(int(self.headers.get("Content-Length", 0))) or b"{}")
                model.requests.append(request)
                text = model.replies[min(len(model.requests), len(model.replies)) - 1]
                base = {"id": f"stub-{len(model.requests)}", "created": int(time.time()),
                        "model": request.get("model", "stub")}
                usage = {"prompt_tokens": 10, "completion_tokens": 10, "total_tokens": 20}
                if not request.get("stream"):
                    self.send_json({**base, "object": "chat.completion", "usage": usage,
                                    "choices": [{"index": 0, "finish_reason": "stop",
                                                 "message": {"role": "assistant", "content": text}}]})
                    return
                self.send_response(200)
                self.send_header("Content-Type", "text/event-stream")
                self.end_headers()
                chunks = [{"choices": [{"index": 0, "delta": {"role": "assistant", "content": text},
                                        "finish_reason": None}]},
                          {"choices": [{"index": 0, "delta": {}, "finish_reason": "stop"}], "usage": usage}]
                for chunk in chunks:
                    self.wfile.write(f"data: {json.dumps({**base, 'object': 'chat.completion.chunk', **chunk})}\n\n".encode())
                self.wfile.write(b"data: [DONE]\n\n")

        self.server = ThreadingHTTPServer(("127.0.0.1", port), Handler)
        self.url = f"http://127.0.0.1:{self.server.server_address[1]}/v1"
        threading.Thread(target=self.server.serve_forever, daemon=True).start()

    def last_user_messages(self):
        """The last user message of each request, as text."""
        out = []
        for request in self.requests:
            content = (request.get("messages") or [{}])[-1].get("content")
            out.append(content if isinstance(content, str) else json.dumps(content))
        return out

    def close(self):
        self.server.shutdown()
        self.server.server_close()
