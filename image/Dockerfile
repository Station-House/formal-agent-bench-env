# The FormalAgentBench task image: Lean (core + Std, no Mathlib), Python for the grader, uv for the
# harness, and the unprivileged `fabsub` account submissions are compiled as.
#
#   docker build -t fab-lean:4.36.0 image/
FROM ubuntu:24.04

ARG LEAN_VERSION=4.36.0
ENV DEBIAN_FRONTEND=noninteractive ELAN_HOME=/opt/elan

RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git python3 \
 && rm -rf /var/lib/apt/lists/*

# The pinned Lean release, readable by every user. `lean` on PATH is the release's own binary,
# not the elan shim, so it needs no home directory and can't switch toolchains.
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --no-modify-path --default-toolchain "leanprover/lean4:v${LEAN_VERSION}" \
 && /opt/elan/bin/elan toolchain install "leanprover/lean4:v${LEAN_VERSION}" \
 && chmod -R a+rX /opt/elan \
 && printf '#!/bin/sh\nexec /opt/elan/toolchains/leanprover--lean4---v%s/bin/lean "$@"\n' "${LEAN_VERSION}" \
    > /usr/local/bin/lean \
 && chmod 755 /usr/local/bin/lean \
 && lean --version

RUN curl -LsSf https://astral.sh/uv/install.sh | env UV_INSTALL_DIR=/usr/local/bin sh

# Submissions are compiled as this account. It owns nothing, and no program in the image lends
# it another account's rights.
RUN useradd --system --no-create-home --shell /usr/sbin/nologin fabsub \
 && find / -xdev -type f -perm /6000 -exec chmod a-s {} +

WORKDIR /workspace
