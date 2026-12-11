# Propositional translations via realisability

[Open the translator](https://prop-trans-via-realisability.plushechidna8.chatgpt.site) · [Read the note (PDF)](prop-trans-via-realisability.pdf) · [LaTeX source](prop-trans-via-realisability.tex)

Paris-Wilkie and Cook translations proved using a realisability relation, avoiding any cut-elimination in the source theory. The note treats Paris–Wilkie first, then PV and $S^1_2$, and compares the interpretation with Cook and Urquhart’s use of Dialectica.

## Run a translation

Choose **Paris–Wilkie**, enter `exists i < x. R(2*i+1)`, and set **Value of x** to 3. The extracted program returns `(p_1 ∨ p_3 ∨ p_5)`. In **Cook** mode the parameter is a bit width and the result is a Boolean circuit with numbered gates. Switch to **Proof** to enter a Hilbert derivation or try the induction and witness examples.

[Input syntax and editable proofs](INPUT.md) · [Agda sources](agda) · [Web app source](docs) · [Download the self-contained offline app](https://github.com/anupamdas/prop-trans-via-realisability/raw/refs/heads/main/docs/standalone.html)

## Check the mechanisation

For Paris–Wilkie, Agda checks a polynomial bound on the total size of the output proofs and a constant depth bound for every line. The Cook and witnessing modules check circuit compilation, proof transformations and witness extraction. Their general theorems still have arithmetic or feasibility obligations, detailed in the verification guide.

The development uses constructive Agda with `--safe` and `--without-K`. The source and target calculi represent classical reasoning explicitly. The app runs Agda’s JavaScript output in a Web Worker. [Theorem statements, source files and verification scope](FORMALISATION.md).

With Agda 2.9.0 and a recent Node.js (tested with Node 24), run these commands from the repository root.

```sh
./scripts/build.sh
node --test tests/playground.mjs
```

The first command checks the aggregate module and regenerates the JavaScript in `docs/generated/`. To serve the modular app locally, run `python3 -m http.server 8000 --directory docs` and visit `http://localhost:8000`. Running `node scripts/bundle.mjs` rebuilds the downloadable HTML, including the worker, using esbuild 0.27.0. The checked-in standalone file opens directly in a browser.

Anupam Das proposed the interpretation and guided the note. ChatGPT prepared the Agda formalisation, extraction, app and tests at his request. The manuscript contains the AI declaration for the note itself.
