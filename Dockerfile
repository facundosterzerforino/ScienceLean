FROM leanprovercommunity/lean4@sha256:d61f7052fa82e7e726db46984ef4f11c84525eabd4a8d1d20ba80f1ccee34018
ENV ELAN_TOOLCHAIN=stable
WORKDIR /src
COPY *.lean check.sh verify.sh science.sh balances.sci theories.sci counterexample.sci design.sci hypotheses.sci symbolic.sci planning.sci elementary.sci deep.sci scoring.sci prism.sci circuit.sci sample.draft sample.txt lean-toolchain ./
COPY examples/knowledge/ examples/knowledge/
COPY examples/audit/ examples/audit/
COPY examples/certificates/ examples/certificates/
COPY benchmark/ benchmark/
ENTRYPOINT ["/bin/bash", "-lc", "sh verify.sh"]
