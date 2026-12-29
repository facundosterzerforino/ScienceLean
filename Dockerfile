FROM leanprovercommunity/lean4@sha256:d61f7052fa82e7e726db46984ef4f11c84525eabd4a8d1d20ba80f1ccee34018
ENV ELAN_TOOLCHAIN=stable
WORKDIR /src
COPY *.lean check.sh science.sh balances.sci theories.sci counterexample.sci design.sci hypotheses.sci symbolic.sci prism.sci circuit.sci sample.draft sample.txt lean-toolchain ./
COPY examples/knowledge/ examples/knowledge/
ENTRYPOINT ["/bin/bash", "-lc", "lean --version | grep -F 'version 4.10.0,' && sh check.sh"]
