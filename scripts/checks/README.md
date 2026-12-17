# Further checks

Scripts beyond the four in the README: controls that must reject a changed statement or altered data,
and numerical checks of a claim (a constant, a sign, an example), which are evidence, never proof. Each
script says in its docstring what it tests, prints what it checked, and exits with a nonzero status if a
check fails. The paper cites a numerical check only as evidence, by its path. Give every file here, and
every extra file in `scripts/` (such as a build helper CI needs), one line below: its name and what it
does.

- `operator_negative_control.py`: Comparator must reject two changes to the operator theorem, d / 2 to d and
  for-all to exists; the four main checks change only the first theorem.
- `kernel_l1_norm.py`: reproduces the numbers in the paper's remark "What the proof does not give"; evidence,
  not proof.
