# Writing the paper

**One rule: the reader never holds more than one new thing at a time.**

The proof is already correct when it reaches this folder. The paper's job is to make it easy:
a reader should never be more than a page away from something they can check by hand.

## Shape

A well-paced 14-page paper spends its pages like this (2 blocks = 1 page). A quarter comes
before the first proof, and it pays off: by then the reader knows what is proved, why it is
hard, and what the simplest case looks like.

    set the scene      ███████        3.5   a classical proof, examples, the question, its history
    easy result        ██             1     a small case or counterexample, every number written out
    main proof         █████████████  6.5   one lemma per idea, then the assembly
    open questions     ██             1
    credits, AI, refs  ███            1.5

## Page one

The theorem, the idea of its proof in one paragraph with a picture, and one example worked by hand.

## Habits

- **Numbers after every definition.** Hlawka's inequality fails in ℓ∞: x = (1,1,−1),
  y = (1,−1,1), z = (−1,1,1) give 4 on the left and 6 on the right. Thirty seconds to check.
- **A witness for every claim.** "1/2 cannot be improved": A = diag(0, d) and V = diag(d/2, 0)
  give Q = 0, so ‖P − Q‖ = 1.
- **The problem as a numbered Question**, with who posed it and the best result before ours.
- **One new idea per lemma, introduced by why it comes next.** "The next lemma lifts this bound
  from numbers to Hermitian matrices."
- **Every computation shown.** If a step takes four lines, write four lines, not "one checks".
- **Say why the punchline works.** "1/2 enters at one place: the drift speed v/(d − v) must
  stay below 1."
- **Say what the proof does not give.** "The bound never drops below 0.914: the subspaces are
  less than a right angle apart, not necessarily close."
- **Name the reader** and what they need: "graduate students who know the spectral theorem;
  no Lean needed."
- **A precise AI disclosure**: what the AI found, what the author checked, who is responsible.

## Paper and Lean

Each lemma's name in the paper is a Lean file name: Lemma "Speed limit" is proved in
`lean/Proof/SpeedLimit.lean`, and `BLUEPRINT.md` lists every pair. A reader can check any
paragraph against its Lean proof.

Say once, near the start, where the formal statement lives (`lean/Challenge.lean` in the named
repository) and what it covers. If the Lean proves less than the paper (matrices but not
operators, say), name the part checked only on paper.

## Done when

- [ ] page one has the theorem, the idea, a picture and a hand-worked example
- [ ] every definition has an example; every lemma has a why-next sentence
- [ ] no "clearly" or "one checks" hides more than one line
- [ ] a remark says what the proof does not give
- [ ] every lemma names its Lean file, with `\lean{...}` as the last thing in its statement
- [ ] a reader new to the paper has marked every step they had to reconstruct, and each mark is fixed
- [ ] no author, address or email
