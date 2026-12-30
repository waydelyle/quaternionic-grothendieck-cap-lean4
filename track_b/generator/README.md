# Generator (UNTRUSTED)

These scripts proposed the numbers in `../data/`. The verifiers do not import them, and an auditor does not need them. They use scipy.

* `gen_KGH.py`, `kgh_fiber.py`, `kgh_fast.py`, `arb_tools.py`, `kgh_profiles.json`: windows, weight nodes, sextics for Theorem A.
* `gen_K32.py`, `gen_K42.py`: subdivision and dual parameters for Theorems B and C.
* `cert_real_data.json`: dual parameters for Theorem 5. `freeze.py` also runs the float search for the cells of Theorem 6.

    OUT=./out KT_H=1.2106 KT_3=1.1142 KT_4=1.164 ./run.sh && python3 freeze.py ./out      (about 45 s on 4 processes, overwrites ../data)

Attempts to gain one more digit failed: 1.2107 (window 14), 1.11425 (3->2), 1.1642 (4->2).
