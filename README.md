# A proof of Swisher's (K.3) supercongruence (Conjecture 5.2 of Li and Wang)

Zenodo (permanent record of the note): [doi.org/10.5281/zenodo.25424138](https://doi.org/10.5281/zenodo.25424138)

Note: [PDF](paper/Fong-Swisher-K3.pdf). Lean 4 proof by Matthew Fong (Tonbridge School, Tonbridge, UK), December 2026.

**Source.** Li and Wang, *q-Analogues of Van Hamme's (K.2) supercongruence and its refinement*, arXiv:2612.20892, Conjecture 5.2 (Swisher's (K.3)).

For a prime p > 5 and s ≥ 0 let S(s) = Σ_{k=0}^{(p^s−1)/2} (42k+5) C(2k,k)³ / 4096^k. `P035.main_theorem` proves that for every prime p > 5 and every r ≥ 1 the numerator of S(r) − (−1)^((p−1)/2) · p · S(r−1) is divisible by p^{4r}. The case r = 1 is Van Hamme's (K.2), proved by Osburn and Zudilin; the cases r ≥ 2 are new as far as we know. Swisher's arXiv text of (K.3) carries an extra minus sign that contradicts (K.2) at r = 1; this is the form stated by Li and Wang.

## What is checked

Every push runs [`.github/workflows/lean.yml`](.github/workflows/lean.yml), which builds `Problems/P035.lean` against a pinned Mathlib, confirms that it contains no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `opaque`, checks that `P035.main_theorem` uses only `propext`, `Classical.choice` and `Quot.sound`, and re-checks the compiled proof with `leanchecker`.

## Build it yourself

```bash
git clone https://github.com/matthewfongappdev-lgtm/swisher-k3-supercongruence
cd swisher-k3-supercongruence
lake exe cache get
lake build
bash scripts/check.sh
```

Lean `v4.37.0-rc2`, Mathlib commit `bdc725ffaa1df8a7d6e06c6ea92c75b5b98ffe96`.

## How the result was found

The result was found with an automated pipeline in which large language models (OpenAI GPT and Anthropic Claude models) proposed problems, wrote proofs, reviewed each other's work and produced this Lean formalisation. The author designed the pipeline, selected the problems and made all judgement calls. No result relies on trusting a model: the theorem is machine-checked.
