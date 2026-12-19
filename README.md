# Resolution of the Puthenpurakal, Watanabe, and Yoshida Conjecture on the Strong Rees Property

Author: **Lluis Eriksson**

This repository contains the complete LaTeX manuscript, exact zero-float verification suite, 60-digit `mpmath` check, adversarial `pytest` suite, and pure-`Init` Lean 4.36.0 formalization accompanying:

> *Resolution of the Puthenpurakal, Watanabe, and Yoshida Conjecture on the Strong Rees Property*

resolving Conjecture 6.2 of T. J. Puthenpurakal, K.-i. Watanabe, and K.-i. Yoshida, *The strong Rees property of powers of the maximal ideal and Takahashi-Dao's question*, J. Algebra **571** (2021), 297-315 (`arXiv:1708.06090`).

## Verification Commands

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
python verify/check_tex_parity.py
pytest -W error -v tests/
python lean/check_audit.py
sha256sum --check SHA256SUMS
```

## License

MIT License (see `LICENSE`).
