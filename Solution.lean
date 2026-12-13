/-
Copyright 2026 The Formal Conjectures Authors.
Adapted for standalone verification. The game or graph definitions follow
Formal Conjectures. This file supplies new proofs and omits project attributes.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import CliqueGame

/-!
# Erdős 778. Consecutive clique games and lower density

We prove Theorem 1 and Propositions 5–7 of Malekshahian and Spiro.
Counting the unpaired edges gives the three-step exclusion already
for n ≥ 3, along the lines of Remark 8. The general question is open.
-/

@[expose] public section

open Filter

namespace Erdos778

abbrev Ed (n : ℕ) := Sym2 (Fin n)
abbrev Bag (n : ℕ) := Finset (Ed n)
abbrev Wins (n : ℕ) (fuel : ℕ) (turn : Bool) (r b : Bag n) : Prop :=
  FirstWins n 1 1 (fun r b => (graphOf b).cliqueNum < (graphOf r).cliqueNum) fuel turn r b

/-- Count moved red edges whose mate is still free or is also red. -/
def owed {m : ℕ} (τ : Ed m → Ed m) (R B : Bag m) : Bag m :=
  R.filter fun e => e ∈ boardEdges m ∧ τ e ≠ e ∧ (τ e ∉ B ∨ τ e ∈ R)

abbrev switch {m : ℕ} (u v : Fin m) : Ed m → Ed m := Sym2.map (Equiv.swap u v)

end Erdos778

namespace Erdos778

open SimpleGraph

variable {n m : ℕ}

/-! ## Comparing cliques -/

private theorem adj_set {A : Bag m} {u v : Fin m} :
    (graphOf A).Adj u v ↔ s(u,v) ∈ A ∧ u ≠ v :=
  fromEdgeSet_adj _

private theorem board_mem {u v : Fin m} :
    s(u,v) ∈ boardEdges m ↔ u ≠ v := by
  rw [boardEdges, mem_edgeFinset, mem_edgeSet, top_adj]

/-- A blue clique on the small board lifts to the large one. -/
private theorem lift_clique (j : Fin n ↪ Fin m) {r : Bag n} {B : Bag m}
    (h : ∀ e ∈ r, j.sym2Map e ∈ B) :
    (graphOf r).cliqueNum ≤ (graphOf B).cliqueNum := by
  obtain ⟨s, hs⟩ := exists_isNClique_cliqueNum (G := graphOf r)
  have ht : (graphOf B).IsClique (s.map j : Finset _) := by
    intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    have hab := hs.isClique ha hb (fun e => huv (congrArg j e))
    exact adj_set.mpr ⟨h s(a,b) (adj_set.mp hab).1, huv⟩
  simpa only [Finset.card_map, hs.card_eq] using ht.card_le_cliqueNum

/-- The part of a large red clique on the embedded board is red there. -/
private theorem restrict_clique (j : Fin n ↪ Fin m) {b : Bag n} {R : Bag m}
    (h : ∀ e ∈ boardEdges n, j.sym2Map e ∈ R → e ∈ b)
    {s : Finset (Fin m)} (hs : (graphOf R).IsClique s) :
    (Finset.univ.filter fun i => j i ∈ s).card ≤ (graphOf b).cliqueNum := by
  have ht : (graphOf b).IsClique (Finset.univ.filter fun i => j i ∈ s : Finset _) := by
    intro a ha b hb hab
    have hp := hs (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 (j.injective.ne hab)
    exact adj_set.mpr ⟨h s(a,b) (board_mem.mpr hab) (adj_set.mp hp).1, hab⟩
  exact ht.card_le_cliqueNum

private theorem board_map (j : Fin n ↪ Fin m) (e : Ed n) (he : e ∈ boardEdges n) :
    j.sym2Map e ∈ boardEdges m := by
  induction e using Sym2.inductionOn with
  | _ i k => exact board_mem.mpr (j.injective.ne (board_mem.mp he))

/-- In a completed game a strict winner has a triangle, unless the board is smaller. -/
private theorem winner_size {r b : Bag n} (full : boardEdges n \ (r ∪ b) = ∅)
    (win : (graphOf b).cliqueNum < (graphOf r).cliqueNum) :
    min n 3 ≤ (graphOf r).cliqueNum := by
  by_cases h : ∃ a c : Fin n, (graphOf b).Adj a c
  · obtain ⟨a, c, h⟩ := h
    have hc : (graphOf b).IsClique ({a,c} : Finset _) := by
      simp only [Finset.coe_insert, Finset.coe_singleton, isClique_pair]
      exact fun _ => h
    have hle := hc.card_le_cliqueNum
    rw [Finset.card_pair h.ne] at hle
    omega
  have hc : (graphOf r).IsClique (Finset.univ : Finset (Fin n)) := by
    intro a _ c _ hac
    refine adj_set.mpr ⟨?_, hac⟩
    have hu := Finset.sdiff_eq_empty_iff_subset.mp full (board_mem.mpr hac)
    exact (Finset.mem_union.mp hu).resolve_right fun hb => h ⟨a,c,adj_set.mpr ⟨hb,hac⟩⟩
  exact (min_le_left _ _).trans (by simpa using hc.card_le_cliqueNum)

/-- Every red edge joining two outside vertices uses the same two endpoints.
They have at most one common red neighbor inside, and none when n = 2. -/
def Limit (j : Fin n ↪ Fin m) (R : Bag m) : Prop :=
  ∃ v w : Fin m, (∀ a b, a ∉ Set.range j → b ∉ Set.range j →
    (graphOf R).Adj a b → a = v ∨ a = w) ∧
    (v ≠ w → ∀ t : Finset (Fin n), (∀ i ∈ t, s(v,j i) ∈ R ∧ s(w,j i) ∈ R) →
      t.card + 2 ≤ min n 3)

private theorem compare_scores (j : Fin n ↪ Fin m) {R B : Bag m} {r b : Bag n}
    (guard : Limit j R) (hr : ∀ e ∈ boardEdges n, j.sym2Map e ∈ R → e ∈ b)
    (hb : ∀ e ∈ r, j.sym2Map e ∈ B) (full : boardEdges n \ (r ∪ b) = ∅)
    (win : (graphOf b).cliqueNum < (graphOf r).cliqueNum) :
    (graphOf R).cliqueNum ≤ (graphOf B).cliqueNum := by
  obtain ⟨s, hs⟩ := exists_isNClique_cliqueNum (G := graphOf R)
  let t := Finset.univ.filter fun i => j i ∈ s
  let u := s \ t.map j
  have ht : t.card ≤ (graphOf b).cliqueNum := restrict_clique j hr hs.isClique
  have hsle : s.card = t.card + u.card := by
    have hsub : t.map j ⊆ s := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
      exact (Finset.mem_filter.mp hi).2
    simpa only [Finset.card_map, Nat.add_comm] using
      (Finset.card_sdiff_add_card_eq_card hsub).symm
  rw [← hs.card_eq]
  apply le_trans _ (lift_clique j hb)
  by_cases h : u.card ≤ 1
  · omega
  obtain ⟨v, w, ends, count⟩ := guard
  have out (a) (ha : a ∈ u) : a ∉ Set.range j := by
    obtain ⟨has, hat⟩ := Finset.mem_sdiff.mp ha
    rintro ⟨i, rfl⟩
    exact hat (Finset.mem_map.mpr ⟨i, by simp [t, has], rfl⟩)
  have sub : u ⊆ {v,w} := by
    intro a ha
    obtain ⟨c, hc, hca⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({a} : Finset _).card < u.card by rw [Finset.card_singleton]; omega)
    rw [Finset.mem_singleton] at hca
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      ends a c (out a ha) (out c hc)
        (hs.isClique (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hc).1 (Ne.symm hca))
  have eq := Finset.eq_of_subset_of_card_le sub (Finset.card_le_two.trans (by omega))
  have vw : v ≠ w := by rintro rfl; simp [eq] at h
  have spoke (a) (ha : a ∈ u) (i) (hi : i ∈ t) : s(a, j i) ∈ R :=
    (adj_set.mp (hs.isClique (Finset.mem_sdiff.mp ha).1 (Finset.mem_filter.mp hi).2
      (fun e => out a ha ⟨i,e.symm⟩))).1
  have bound := count vw t fun i hi =>
    ⟨spoke v (by simp [eq]) i hi, spoke w (by simp [eq]) i hi⟩
  rw [hsle,eq,Finset.card_pair vw]
  exact bound.trans (winner_size full win)

/-- A plan prescribes answers outside the embedded board. -/
structure Plan (n m : ℕ) where
  j : Fin n ↪ Fin m
  safe : Bag m → Bag m → Prop
  grow : ∀ {R B B'}, safe R B → B ⊆ B' → safe R B'
  inside : ∀ {R B} e, safe R B → safe (insert (j.sym2Map e) R) B
  reply : ∀ {R B} x, safe R B → x ∈ boardEdges m \ (R ∪ B) →
    safe (insert x R) B ∨ ∃ y ∈ boardEdges m \ (insert x R ∪ B), safe (insert x R) (insert y B)
  score : ∀ {R B}, safe R B → Limit j R

end Erdos778

namespace Erdos778

/-! ## Playing the smaller game inside the larger one -/

namespace Simulation

variable {n m : ℕ}

private def unused (r b : Bag n) : Bag n := boardEdges n \ (r ∪ b)

private theorem mem_unused {r b : Bag n} {x : Ed n} :
    x ∈ unused r b ↔ x ∈ boardEdges n ∧ x ∉ r ∧ x ∉ b := by
  simp [unused]

/-- A winning strategy with singleton moves and no fuel counter. -/
private inductive Strategy : Bool → Bag n → Bag n → Prop where
  | done {t r b} : unused r b = ∅ →
      (graphOf b).cliqueNum < (graphOf r).cliqueNum → Strategy t r b
  | first {r b e} : e ∈ unused r b → Strategy false (insert e r) b → Strategy true r b
  | second {r b} : (unused r b).Nonempty →
      (∀ e ∈ unused r b, Strategy true r (insert e b)) → Strategy false r b

private theorem strategy_of_wins {fuel : ℕ} {t : Bool} {r b : Bag n}
    (hw : Wins n fuel t r b) (hlen : (unused r b).card ≤ fuel) : Strategy t r b := by
  induction fuel generalizing t r b with
  | zero =>
    exact .done (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hlen))
      (by simpa only [Wins, FirstWins] using hw)
  | succ k ih =>
    have hfree : boardEdges n \ (r ∪ b) = unused r b := rfl
    by_cases h : unused r b = ∅
    · exact .done h (by simpa only [Wins, FirstWins, hfree, h, ite_true] using hw)
    have ne := Finset.nonempty_iff_ne_empty.mpr h
    have hmin : min 1 (unused r b).card = 1 := min_eq_left (Finset.card_pos.mpr ne)
    have dec (e) (he : e ∈ unused r b) :
        (unused (insert e r) b).card ≤ k ∧ (unused r (insert e b)).card ≤ k := by
      have hlt := (Finset.card_erase_lt_of_mem he).trans_le hlen
      have h₁ : unused (insert e r) b = (unused r b).erase e := by
        ext; simp only [mem_unused, Finset.mem_erase, Finset.mem_insert]; tauto
      have h₂ : unused r (insert e b) = (unused r b).erase e := by
        ext; simp only [mem_unused, Finset.mem_erase, Finset.mem_insert]; tauto
      rw [h₁, h₂]
      exact ⟨Nat.le_of_lt_succ hlt, Nat.le_of_lt_succ hlt⟩
    cases t <;> simp only [Wins, FirstWins, hfree, h, ite_false, hmin, Bool.false_eq_true,
      ite_true] at hw
    · refine .second ne fun e he => ih ?_ (dec e he).2
      simpa using hw {e} (Finset.singleton_subset_iff.mpr he) (by simp)
    · obtain ⟨s, hs, hcard, next⟩ := hw
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard
      have he := Finset.singleton_subset_iff.mp hs
      exact .first he (ih (by simpa using next) (dec e he).1)

private theorem opening (h : AliceWinsClique n) : Strategy true (∅ : Bag n) ∅ :=
  strategy_of_wins (fuel := (boardEdges n).card) h (by simp [unused])

private theorem Strategy.respond {r b : Bag n} {e : Ed n}
    (s : Strategy false r b) (he : e ∈ unused r b) : Strategy true r (insert e b) := by
  cases s with
  | done h _ => simp [h] at he
  | second _ next => exact next e he

variable {P : Plan n m} {R B : Bag m} {r b : Bag n} {t u : Bool}

/-- Big Red's moves in the copy are precisely small second-player moves.
Big Blue may already have claimed more than small first-player moves. -/
private structure Aligned (P : Plan n m) (R B : Bag m) (r b : Bag n) : Prop where
  red : ∀ e ∈ boardEdges n, P.j.sym2Map e ∈ R ↔ e ∈ b
  blue : ∀ e ∈ r, P.j.sym2Map e ∈ B

/-- On a full big board, all small moves still available map to Blue.
Finish the small game, retaining the inclusions needed for the score comparison. -/
private theorem finish (full : unused R B = ∅) (safe : P.safe R B)
    (small : Strategy u r b) (red : ∀ e ∈ boardEdges n, P.j.sym2Map e ∈ R → e ∈ b)
    (blue : ∀ e ∈ r, P.j.sym2Map e ∈ B) :
    (graphOf R).cliqueNum ≤ (graphOf B).cliqueNum := by
  induction small with
  | done done hw => exact compare_scores P.j (P.score safe) red blue done hw
  | @first r b e he _ ih =>
    obtain ⟨he', _, hb⟩ := mem_unused.mp he
    have hB : P.j.sym2Map e ∈ B := by
      by_contra hn
      have hfree : P.j.sym2Map e ∈ unused R B :=
        mem_unused.mpr ⟨board_map P.j e he', fun h => hb (red e he' h), hn⟩
      simp [full] at hfree
    refine ih red ?_
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hB
    · exact blue x hx
  | second ne _ ih =>
    obtain ⟨e, he⟩ := ne
    exact ih e he (fun x hx h => Finset.mem_insert_of_mem (red x hx h)) blue

/-- After an outside move, Blue may owe a reply before resuming the simulation. -/
private inductive Phase (P : Plan n m) (R B : Bag m) : Bool → Bool → Prop where
  | red : P.safe R B → Phase P R B true false
  | blue : P.safe R B → Phase P R B false true
  | outside : (P.safe R B ∨ ∃ y ∈ unused R B, P.safe R (insert y B)) →
      Phase P R B false false

private theorem simulate (big : Strategy t R B) (small : Strategy u r b)
    (a : Aligned P R B r b) (phase : Phase P R B t u) : False := by
  induction big generalizing u r b with
  | @done _ R B full hw =>
    have safe : P.safe R B := by
      cases phase with
      | red h | blue h => exact h
      | outside h => simpa [full] using h
    exact (finish full safe small (fun e he => (a.red e he).mp) a.blue).not_gt hw
  | @first R B x hx _ ih =>
    cases phase with
    | red safe =>
      by_cases inside : ∃ e ∈ boardEdges n, P.j.sym2Map e = x
      · obtain ⟨e, he, rfl⟩ := inside
        obtain ⟨_, hR, hB⟩ := mem_unused.mp hx
        have he' : e ∈ unused r b := mem_unused.mpr
          ⟨he, fun h => hB (a.blue e h), fun h => hR ((a.red e he).mpr h)⟩
        refine ih (small.respond he') ⟨?_, a.blue⟩ (.blue (P.inside e safe))
        intro y hy
        simp only [Finset.mem_insert, P.j.sym2Map.injective.eq_iff, a.red y hy]
      · have out : ∀ e ∈ boardEdges n, P.j.sym2Map e ≠ x := fun e he h => inside ⟨e, he, h⟩
        refine ih small ⟨?_, a.blue⟩ (.outside (P.reply x safe hx))
        intro y hy
        simp only [Finset.mem_insert, out y hy, false_or, a.red y hy]
  | @second R B ne _ ih =>
    -- Without a prescribed small move, use a required reply or any spare edge.
    have spare (s : Strategy false r b)
        (ans : P.safe R B ∨ ∃ y ∈ unused R B, P.safe R (insert y B)) : False := by
      obtain ⟨y, hy, hs⟩ : ∃ y ∈ unused R B, P.safe R (insert y B) := by
        rcases ans with safe | reply
        · obtain ⟨y, hy⟩ := ne
          exact ⟨y, hy, P.grow safe (Finset.subset_insert _ _)⟩
        · exact reply
      exact ih y hy s ⟨a.red, fun e he => Finset.mem_insert_of_mem (a.blue e he)⟩
        (.red hs)
    cases phase with
    | outside ans => exact spare small ans
    | blue safe =>
      cases small with
      | done full hw => exact spare (.done full hw) (.inl safe)
      | @first _ _ e he next =>
        obtain ⟨he', _, hb⟩ := mem_unused.mp he
        -- A spare move may have taken the desired edge earlier.
        obtain ⟨y, hy, hB⟩ : ∃ y ∈ unused R B, P.j.sym2Map e ∈ insert y B := by
          by_cases h : P.j.sym2Map e ∈ B
          · obtain ⟨y, hy⟩ := ne
            exact ⟨y, hy, Finset.mem_insert_of_mem h⟩
          · exact ⟨P.j.sym2Map e, mem_unused.mpr
              ⟨board_map P.j e he', fun hR => hb ((a.red e he').mp hR), h⟩, Finset.mem_insert_self ..⟩
        refine ih y hy next ⟨a.red, ?_⟩
          (.red (P.grow safe (Finset.subset_insert _ _)))
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hB
        · exact Finset.mem_insert_of_mem (a.blue x hx)

/-- The simulated game starts on Blue's turn with no red edge in the copy. -/
private theorem runPlan (h : AliceWinsClique n) (big : Strategy false R B)
    (P : Plan n m) (start : P.safe R B) (avoids : ∀ e ∈ boardEdges n, P.j.sym2Map e ∉ R) :
    False := by
  refine simulate big (opening h) (P := P) ⟨?_, by simp⟩ (.blue start)
  intro x hx
  simp only [avoids x hx, Finset.notMem_empty]

end Simulation
end Erdos778

namespace Erdos778

variable {n m : ℕ} {R B B' : Bag m} {τ : Ed m → Ed m}

/-! ## Replies under an involution -/

theorem owed_grow (τ : Ed m → Ed m) (R : Bag m) (h : B ⊆ B') :
    (owed τ R B').card ≤ (owed τ R B).card := by
  apply Finset.card_le_card
  intro e he
  obtain ⟨hr, he, hn, hb⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hr, he, hn, hb.imp_left (fun h' ht => h' (h ht))⟩

theorem owed_fixed (ht : Function.Involutive τ) {d : Ed m} (hd : τ d = d) (R B : Bag m) :
    (owed τ (insert d R) B).card ≤ (owed τ R B).card := by
  apply Finset.card_le_card
  intro e he
  obtain ⟨hr, he, hn, hb⟩ := Finset.mem_filter.mp he
  have ne : e ≠ d := by rintro rfl; exact hn hd
  have nt : τ e ≠ d := fun h => ne (ht.injective (h.trans hd.symm))
  exact Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp hr).resolve_left ne, he, hn,
    hb.imp_right (fun h => (Finset.mem_insert.mp h).resolve_left nt)⟩

theorem owed_step {d : Ed m} (hd : d ∈ boardEdges m \ (R ∪ B)) (τ : Ed m → Ed m) :
    (owed τ (insert d R) B).card ≤ (owed τ R B).card + 1 := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_insert_le d _)
  intro e he
  obtain ⟨hr, he, hn, hb⟩ := Finset.mem_filter.mp he
  rcases Finset.mem_insert.mp hr with rfl | hr
  · exact Finset.mem_insert_self ..
  apply Finset.mem_insert_of_mem
  refine Finset.mem_filter.mpr ⟨hr, he, hn, ?_⟩
  rcases hb with h | h
  · exact .inl h
  rcases Finset.mem_insert.mp h with h | h
  · exact .inl (fun he => (Finset.mem_sdiff.mp hd).2 (Finset.mem_union_right _ (h ▸ he)))
  · exact .inr h

theorem owed_reply {k : ℕ} (ht : Function.Involutive τ)
    (maps : ∀ d ∈ boardEdges m, τ d ∈ boardEdges m) {d : Ed m}
    (h : (owed τ R B).card ≤ 2 * k) (hd : d ∈ boardEdges m \ (R ∪ B)) :
    (owed τ (insert d R) B).card ≤ 2 * k ∨
      ∃ y ∈ boardEdges m \ (insert d R ∪ B), (owed τ (insert d R) (insert y B)).card ≤ 2 * k := by
  -- A finite set closed under a fixed-point-free involution splits into pairs.
  have parity (s : Bag m) (hs : ∀ e ∈ s, τ e ∈ s ∧ τ e ≠ e) : s.card % 2 = 0 := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with rfl | ⟨e, he⟩
      · simp
      obtain ⟨hts, hne⟩ := hs e he
      have hte := Finset.mem_erase.mpr ⟨hne, hts⟩
      have rest : ((s.erase e).erase (τ e)).card % 2 = 0 := by
        apply ih _ ((Finset.erase_ssubset hte).trans (Finset.erase_ssubset he))
        intro x hx
        obtain ⟨hne', hx⟩ := Finset.mem_erase.mp hx
        obtain ⟨hne'', hx⟩ := Finset.mem_erase.mp hx
        obtain ⟨htx, hnx⟩ := hs x hx
        exact ⟨Finset.mem_erase.mpr ⟨ht.injective.ne hne'', Finset.mem_erase.mpr
          ⟨fun h => hne' ((ht x).symm.trans (congrArg τ h)), htx⟩⟩, hnx⟩
      have := Finset.card_erase_add_one he
      have := Finset.card_erase_add_one hte
      omega
  let s := owed τ (insert d R) B
  have hstep : s.card ≤ 2 * k + 1 := (owed_step hd τ).trans (Nat.succ_le_succ h)
  by_cases low : s.card ≤ 2 * k
  · exact .inl low
  -- If the count reaches 2k + 1, the mates cannot all be red.
  have free : ∃ e ∈ s, τ e ∉ insert d R := by
    by_contra! closed
    have even := parity s fun e he => by
      obtain ⟨hr, hm, hn, _⟩ := Finset.mem_filter.mp he
      exact ⟨Finset.mem_filter.mpr ⟨closed e he, maps e hm, ht.injective.ne hn,
        .inr (by rw [ht e]; exact hr)⟩, hn⟩
    omega
  obtain ⟨e, he, hfree⟩ := free
  obtain ⟨_, hm, _, hb⟩ := Finset.mem_filter.mp he
  refine .inr ⟨τ e, Finset.mem_sdiff.mpr ⟨maps e hm, ?_⟩, ?_⟩
  · exact fun hu => (hb.resolve_right hfree) ((Finset.mem_union.mp hu).resolve_left hfree)
  have sub : owed τ (insert d R) (insert (τ e) B) ⊆ s.erase e := by
    intro x hx
    obtain ⟨hr, hm, hn, hb⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hr, hm, hn, ?_⟩⟩
    · rintro rfl
      exact (hb.resolve_right hfree) (Finset.mem_insert_self ..)
    · exact hb.imp_left (fun h h' => h (Finset.mem_insert_of_mem h'))
  exact (Finset.card_le_card sub).trans
    (Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem he).trans_le hstep))

theorem owed_common {k : ℕ} {u v : Fin m} (huv : u ≠ v) (j : Fin n ↪ Fin m)
    (hj : ∀ i, j i ≠ u ∧ j i ≠ v) (h : (owed (switch u v) R B).card ≤ 2 * k)
    (t : Finset (Fin n)) (hs : ∀ i ∈ t, s(u,j i) ∈ R ∧ s(v,j i) ∈ R) : t.card ≤ k := by
  have diff (i l : Fin n) : s(u,j i) ≠ s(v,j l) := by
    simp [huv, (hj i).2]
  have spokes (i) (hi : i ∈ t) :
      s(u,j i) ∈ owed (switch u v) R B ∧ s(v,j i) ∈ owed (switch u v) R B := by
    obtain ⟨h₁, h₂⟩ := hs i hi
    have fix := Equiv.swap_apply_of_ne_of_ne (hj i).1 (hj i).2
    have left : switch u v s(u,j i) = s(v,j i) := by simp [switch, fix]
    have right : switch u v s(v,j i) = s(u,j i) := by simp [switch, fix]
    have board (x : Fin m) (hx : j i ≠ x) : s(x,j i) ∈ boardEdges m :=
      SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr
        ((SimpleGraph.top_adj ..).mpr hx.symm))
    constructor
    · exact Finset.mem_filter.mpr ⟨h₁, board u (hj i).1, left ▸ (diff i i).symm,
        .inr (left.symm ▸ h₂)⟩
    · exact Finset.mem_filter.mpr ⟨h₂, board v (hj i).2, right ▸ diff i i,
        .inr (right.symm ▸ h₁)⟩
  -- Each common neighbor contributes one edge to each of two disjoint images.
  let S (x : Fin m) := t.image fun i => s(x,j i)
  have card (x) : (S x).card = t.card := Finset.card_image_of_injective _ fun _ _ he =>
    j.injective (Sym2.congr_right.mp he)
  have dis : Disjoint (S u) (S v) := by
    refine Finset.disjoint_left.mpr fun e h₁ h₂ => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨l, _, h⟩ := Finset.mem_image.mp h₂
    exact diff i l h.symm
  have sub : S u ∪ S v ⊆ owed (switch u v) R B := by
    intro e he
    rcases Finset.mem_union.mp he with he | he <;>
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    · exact (spokes i hi).1
    · exact (spokes i hi).2
  have bound := (Finset.card_le_card sub).trans h
  rw [Finset.card_union_of_disjoint dis, card, card] at bound
  omega

end Erdos778

namespace Erdos778

/-- Choose a triple covering the two red opening moves. -/
theorem choose_third {n : ℕ} (hn : 3 ≤ n) {x y z : Fin (n + 3)}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {d : Ed (n + 3)}
    (hd : d ∈ boardEdges (n + 3) \ ({s(x,y)} ∪ {s(x,z)})) :
    ∃ (w : Fin (n + 3)) (j : Fin n ↪ Fin (n + 3)),
      x ≠ w ∧ z ≠ w ∧ y ≠ w ∧ d ≠ s(x,w) ∧ d ≠ s(z,w) ∧
      (∀ i, j i ≠ x ∧ j i ≠ z ∧ j i ≠ w) ∧
      (∀ a, a ∈ Set.range j ∨ a = x ∨ a = z ∨ a = w) ∧
      (∀ a b, s(j a, j b) ≠ d) := by
  have hcard : d.toFinset.card = 2 :=
    d.card_toFinset_of_not_isDiag
      ((⊤ : SimpleGraph (Fin (n + 3))).not_isDiag_of_mem_edgeFinset (Finset.mem_sdiff.mp hd).1)
  obtain ⟨w, hxw, hzw, hyw, hdx, hdz, hit⟩ :
      ∃ w, x ≠ w ∧ z ≠ w ∧ y ≠ w ∧ d ≠ s(x,w) ∧ d ≠ s(z,w) ∧
        (x ∈ d ∨ z ∈ d ∨ w ∈ d) := by
    by_cases h : x ∈ d ∨ z ∈ d
    · -- The edge already meets the triple, so keep its other endpoint outside.
      have hlt : ({x, y, z} ∪ d.toFinset).card < (Finset.univ : Finset (Fin (n + 3))).card := by
        apply lt_of_le_of_lt (Finset.card_union_le _ _)
        rw [Finset.card_triple_eq_three_iff.mpr ⟨hxy, hxz, hyz⟩, hcard,
          Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Sym2.mem_toFinset, not_or] at hw
      obtain ⟨⟨hwx, hwy, hwz⟩, hwd⟩ := hw
      refine ⟨w, Ne.symm hwx, Ne.symm hwz, Ne.symm hwy, ?_, ?_, h.imp_right Or.inl⟩
      · exact fun he => hwd (he.symm ▸ Sym2.mem_mk_right x w)
      · exact fun he => hwd (he.symm ▸ Sym2.mem_mk_right z w)
    · -- Otherwise choose an endpoint of the edge different from y.
      obtain ⟨w, hw, hwy⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({y} : Finset _).card < d.toFinset.card by simp [hcard])
      have hwd := Sym2.mem_toFinset.mp hw
      obtain ⟨hx, hz⟩ := not_or.mp h
      refine ⟨w, fun he => hx (he.symm ▸ hwd), fun he => hz (he.symm ▸ hwd),
        Ne.symm (mt Finset.mem_singleton.mpr hwy), ?_, ?_, .inr (.inr hwd)⟩
      · exact fun he => hx (he.symm ▸ Sym2.mem_mk_left x w)
      · exact fun he => hz (he.symm ▸ Sym2.mem_mk_left z w)
  let C := Finset.univ \ ({x, z, w} : Finset (Fin (n + 3)))
  let k : Fin n ≃ ↥C := Fintype.equivOfCardEq (by
    unfold C
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_triple_eq_three_iff.mpr ⟨hxz, hxw, hzw⟩, Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel])
  let j : Fin n ↪ Fin (n + 3) := k.toEmbedding.trans (Function.Embedding.subtype (· ∈ C))
  have hj (i : Fin n) : j i ≠ x ∧ j i ≠ z ∧ j i ≠ w := by
    change (k i).val ≠ x ∧ (k i).val ≠ z ∧ (k i).val ≠ w
    simpa using (Finset.mem_sdiff.mp (k i).property).2
  refine ⟨w, j, hxw, hzw, hyw, hdx, hdz, hj, ?_, ?_⟩
  · intro a
    by_cases ha : a = x ∨ a = z ∨ a = w
    · exact .inr ha
    have haC : a ∈ C := by simpa [C] using ha
    exact .inl ⟨k.symm ⟨a, haC⟩, congrArg Subtype.val (k.apply_symm_apply ⟨a, haC⟩)⟩
  · intro a b he
    simp [← he, (hj a).1.symm, (hj b).1.symm, (hj a).2.1.symm, (hj b).2.1.symm,
      (hj a).2.2.symm, (hj b).2.2.symm] at hit

end Erdos778

namespace Erdos778
open Simulation

variable {n m : ℕ} {j : Fin n ↪ Fin m} {v w : Fin m} {R B : Bag m}

private theorem switch_inv (v w : Fin m) : Function.Involutive (switch v w) := by
  rintro e
  induction e using Sym2.inductionOn with
  | _ a b => simp [switch, Equiv.swap_apply_self]

private theorem switch_board (v w : Fin m) (d : Ed m) (hd : d ∈ boardEdges m) :
    switch v w d ∈ boardEdges m := by
  induction d using Sym2.inductionOn with
  | _ a b => simpa [boardEdges,switch] using hd

private theorem fix_core (hj : ∀ i, j i ≠ v ∧ j i ≠ w) (d : Ed n) :
    switch v w (j.sym2Map d) = j.sym2Map d := by
  have hi (i) := Equiv.swap_apply_of_ne_of_ne (hj i).1 (hj i).2
  induction d using Sym2.inductionOn with
  | _ a b => simp [switch, hi]

private theorem avoiding (hj : ∀ i, j i ≠ v) (e : Ed n) (w : Fin m) :
    j.sym2Map e ≠ s(v,w) := by
  induction e using Sym2.inductionOn with
  | _ a b => simp [hj a,hj b]

/-- Removing one vertex or pairing the two opening endpoints. -/
private theorem two_plans (hn : 2 ≤ n) (h : AliceWinsClique n) {x y : Fin m}
    (big : Strategy false ({s(x,y)} : Bag m) ∅)
    (j : Fin n ↪ Fin m) (v w : Fin m) (hj : ∀ i, j i ≠ v ∧ j i ≠ w)
    (cover : ∀ a, a ∈ Set.range j ∨ a = v ∨ a = w) (hx : x = v)
    (fix : switch v w s(x,y) = s(x,y)) : False := by
  subst x
  let P : Plan n m := { j, safe := fun R B => (owed (switch v w) R B).card ≤ 2 * 0,
                         grow := fun hs hsub => (owed_grow _ _ hsub).trans hs,
                         inside := fun e hs =>
                           (owed_fixed (switch_inv v w) (fix_core hj e) _ _).trans hs,
                         reply := fun _ hs hd => owed_reply (switch_inv v w) (switch_board v w) hs hd,
                         score := fun hs => ⟨v,w,fun a _ ha _ _ => (cover a).resolve_left ha,
                           fun hvw t ht => by have := owed_common hvw j hj hs t ht; omega⟩ }
  apply runPlan h big P
  · change (owed (switch v w) {s(v,y)} ∅).card ≤ 2 * 0
    simpa [owed] using (owed_fixed (switch_inv v w) fix ∅ ∅)
  · exact fun e _ he => avoiding (fun i => (hj i).1) e y (Finset.mem_singleton.mp he)

/-- Malekshahian and Spiro, Propositions 5 and 6. -/
theorem erdos_778.variants.clique_succ {n : ℕ} (hn : 2 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 1) ∧ ¬ AliceWinsClique (n + 2) := by
  constructor <;> intro big <;> cases opening big with
  | done _ hw => exact lt_irrefl _ hw
  | @first _ _ e he next =>
    induction e using Sym2.inductionOn with
    | _ x y =>
      first
      | let j := x.succAboveEmb
        refine two_plans hn h next j x x (fun i => ⟨Fin.succAbove_ne _ _, Fin.succAbove_ne _ _⟩)
          ?_ rfl (by simp [switch])
        intro a
        by_cases ha : a = x
        · exact .inr (.inl ha)
        · left; exact Fin.range_succAbove x ▸ show a ∈ ({x} : Set _)ᶜ from ha
      | have hxy : x ≠ y := board_mem.mp (mem_unused.mp he).1
        let C := Finset.univ \ ({x,y} : Finset (Fin (n+2)))
        let k : Fin n ≃ ↥C := Fintype.equivOfCardEq (by
          unfold C
          rw [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_pair hxy, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel])
        let j : Fin n ↪ Fin (n+2) := k.toEmbedding.trans (Function.Embedding.subtype (· ∈ C))
        refine two_plans hn h next j x y ?_ ?_ rfl (by simp [switch, Sym2.eq_swap])
        · intro i
          change (k i).val ≠ x ∧ (k i).val ≠ y
          simpa using (Finset.mem_sdiff.mp (k i).property).2
        · intro a
          by_cases ha : a = x ∨ a = y
          · exact .inr ha
          have haC : a ∈ C := by simpa [C] using ha
          exact .inl ⟨k.symm ⟨a,haC⟩, congrArg Subtype.val (k.apply_symm_apply ⟨a,haC⟩)⟩

/-- The pair v,w may have one common red neighbor. The two edges to u stay blue. -/
private def Guard (u v w : Fin m) (R B : Bag m) : Prop :=
  s(u,v) ∉ R ∧ s(u,w) ∉ R ∧ (owed (switch v w) R B).card ≤ 2 * 1

private def Locked (u v w : Fin m) (R B : Bag m) : Prop :=
  s(u,v) ∈ B ∧ s(u,w) ∈ B ∧ Guard u v w R B

private def Wait (x z w : Fin m) (R B : Bag m) : Prop :=
  s(x,z) ∈ B ∧ s(x,z) ∉ R ∧ s(x,w) ∉ R ∧ s(z,w) ∉ R ∧
    (owed (switch z w) R B).card ≤ 1 ∧ (owed (switch x w) R B).card ≤ 2

private def Stable (x z w : Fin m) (R B : Bag m) : Prop :=
  Wait x z w R B ∨ Locked x z w R B ∨ Locked z x w R B

variable {x z u : Fin m}

private lemma lock_step (hs : Locked u v w R B) {e : Ed m} (he : e ∈ unused R B) :
    Locked u v w (insert e R) B ∨
      ∃ a ∈ unused (insert e R) B, Locked u v w (insert e R) (insert a B) := by
  obtain ⟨huv,huw,nv,nw,d⟩ := hs
  have keep (a) (ha : a ∈ B) (hn : a ∉ R) : a ∉ insert e R := by
    intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact (mem_unused.mp he).2.2 ha
    · exact hn h
  rcases owed_reply (switch_inv v w) (switch_board v w) d he with hd | ⟨a,ha,hd⟩
  · exact .inl ⟨huv,huw,keep _ huv nv,keep _ huw nw,hd⟩
  · exact .inr ⟨a,ha,Finset.mem_insert_of_mem huv,Finset.mem_insert_of_mem huw,
      keep _ huv nv,keep _ huw nw,hd⟩

private lemma guard_limit (hn : 3 ≤ n) (hj : ∀ i, j i ≠ v ∧ j i ≠ w)
    (cover : ∀ a, a ∈ Set.range j ∨ a = u ∨ a = v ∨ a = w)
    (hg : Guard u v w R B) : Limit j R := by
  refine ⟨v,w,?_,fun hvw t ht => by have := owed_common hvw j hj hg.2.2 t ht; omega⟩
  intro a b ha hb hab
  rcases (cover a).resolve_left ha with rfl | h
  · rcases (cover b).resolve_left hb with rfl | rfl | rfl
    · exact (hab.ne rfl).elim
    · exact (hg.1 (adj_set.mp hab).1).elim
    · exact (hg.2.1 (adj_set.mp hab).1).elim
  · exact h

/-- On the first move off the small board, choose which vertex to isolate.
If Red takes xw, then xw is fixed by the swap on x and w. Otherwise the
swap on z and w incurs at most one extra charge. -/
private lemma start_lock (hxz : x ≠ z) (hxw : x ≠ w) (hzw : z ≠ w)
    (hs : Wait x z w R B) {e : Ed m} (he : e ∈ unused R B) :
    Stable x z w (insert e R) B ∨
      ∃ a ∈ unused (insert e R) B, Stable x z w (insert e R) (insert a B) := by
  obtain ⟨blue,red,nx,nz,dz,dx⟩ := hs
  have hne : s(x,z) ≠ e := fun h => (mem_unused.mp he).2.2 (h ▸ blue)
  have keep : s(x,z) ∉ insert e R := by simp [hne,red]
  have play {a} (ha : a ∈ boardEdges m) (hr : a ∉ insert e R)
      (ok : ∀ B' : Bag m, B ⊆ B' → a ∈ B' → Stable x z w (insert e R) B') :
      Stable x z w (insert e R) B ∨
        ∃ b ∈ unused (insert e R) B, Stable x z w (insert e R) (insert b B) := by
    by_cases h : a ∈ B
    · exact .inl (ok _ (Finset.Subset.refl _) h)
    · exact .inr ⟨a,mem_unused.mpr ⟨ha,hr,h⟩,ok _ (Finset.subset_insert _ _)
        (Finset.mem_insert_self ..)⟩
  by_cases h : s(x,w) = e
  · subst e
    have hz : s(z,w) ∉ insert s(x,w) R := by simp [Ne.symm hxz, hzw, nz]
    apply play (board_mem.mpr hzw) hz
    intro B' hsub hb
    have fix : switch x w s(x,w) = s(x,w) := by simp [switch, Sym2.eq_swap]
    have hzx : s(z,x) = s(x,z) := by rw [Sym2.eq_swap]
    exact .inr (.inr ⟨hsub (by rw [hzx]; exact blue),hb,
      by rw [hzx]; exact keep,hz,
      (owed_grow _ _ hsub).trans ((owed_fixed (switch_inv x w) fix R B).trans dx)⟩)
  · have hx : s(x,w) ∉ insert e R := by simp [h,nx]
    apply play (board_mem.mpr hxw) hx
    intro B' hsub hb
    exact .inr (.inl ⟨hsub blue,hb,keep,hx,
      (owed_grow _ _ hsub).trans ((owed_step he _).trans (by omega))⟩)

private def triplePlan (hn : 3 ≤ n) (j : Fin n ↪ Fin m)
    (hxz : x ≠ z) (hxw : x ≠ w) (hzw : z ≠ w)
    (hj : ∀ i, j i ≠ x ∧ j i ≠ z ∧ j i ≠ w)
    (cover : ∀ a, a ∈ Set.range j ∨ a = x ∨ a = z ∨ a = w) : Plan n m where
  j := j
  safe := Stable x z w
  grow := by
    rintro R B B' (⟨a,b,c,d,h,k⟩ | ⟨a,b,c,d,h⟩ | ⟨a,b,c,d,h⟩) sub
    · exact .inl ⟨sub a,b,c,d,(owed_grow _ _ sub).trans h,(owed_grow _ _ sub).trans k⟩
    · exact .inr (.inl ⟨sub a,sub b,c,d,(owed_grow _ _ sub).trans h⟩)
    · exact .inr (.inr ⟨sub a,sub b,c,d,(owed_grow _ _ sub).trans h⟩)
  inside := by
    intro R B e hs
    have step {a b} (h : ∀ i, j i ≠ a ∧ j i ≠ b) :=
      owed_fixed (switch_inv a b) (fix_core h e) R B
    have dx := step (a:=x) (b:=w) fun i => ⟨(hj i).1,(hj i).2.2⟩
    have dz := step (a:=z) (b:=w) fun i => (hj i).2
    have keep {a b} (ha : ∀ i, j i ≠ a) (hr : s(a,b) ∉ R) : s(a,b) ∉ insert (j.sym2Map e) R :=
      fun h => hr ((Finset.mem_insert.mp h).resolve_left (avoiding ha e b).symm)
    have kx := fun {b} => @keep x b (fun i => (hj i).1)
    have kz := fun {b} => @keep z b (fun i => (hj i).2.1)
    rcases hs with ⟨a,b,c,d,h,k⟩ | ⟨a,b,c,d,h⟩ | ⟨a,b,c,d,h⟩
    · exact .inl ⟨a,kx b,kx c,kz d,dz.trans h,dx.trans k⟩
    · exact .inr (.inl ⟨a,b,kx c,kx d,dz.trans h⟩)
    · exact .inr (.inr ⟨a,b,kz c,kz d,dx.trans h⟩)
  reply := by
    rintro R B e (hs | hs | hs) he
    · exact start_lock hxz hxw hzw hs he
    · rcases lock_step hs he with h | ⟨a,ha,h⟩
      · exact .inl (.inr (.inl h))
      · exact .inr ⟨a,ha,.inr (.inl h)⟩
    · rcases lock_step hs he with h | ⟨a,ha,h⟩
      · exact .inl (.inr (.inr h))
      · exact .inr ⟨a,ha,.inr (.inr h)⟩
  score := by
    rintro R B (h | h | h)
    · exact guard_limit hn (fun i => (hj i).2) cover
        (B:=B) ⟨h.2.1,h.2.2.1,h.2.2.2.2.1.trans (by decide)⟩
    · exact guard_limit hn (fun i => (hj i).2) cover h.2.2
    · exact guard_limit hn (fun i => ⟨(hj i).1,(hj i).2.2⟩)
        (fun a => (cover a).imp_right (fun h => by tauto)) h.2.2

/-- The three-step exclusion works already at n = 3. The reply invariant
bounds a red clique meeting two exceptional vertices by three. -/
theorem clique_three (hn : 3 ≤ n) (h : AliceWinsClique n) : ¬ AliceWinsClique (n + 3) := by
  intro big
  cases opening big with
  | done _ hw => exact (lt_irrefl _ hw)
  | @first _ _ e he next =>
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy := board_mem.mp (mem_unused.mp he).1
      obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({x,y} : Finset _).card < (Finset.univ : Finset (Fin (n+3))).card by
          rw [Finset.card_pair hxy, Finset.card_univ, Fintype.card_fin]; omega)
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hz
      have hxz := Ne.symm hz.1
      have hyz := Ne.symm hz.2
      have free : s(x,z) ∈ unused ({s(x,y)} : Bag (n+3)) ∅ := by
        simp [mem_unused,hxz,hxy,Ne.symm hyz]
      cases next.respond free with
      | done full _ =>
        have hey : s(y,z) ∈ unused ({s(x,y)} : Bag (n+3)) {s(x,z)} := by
          simp [mem_unused,hyz,Ne.symm hxy,Ne.symm hxz,Ne.symm hyz]
        change unused ({s(x,y)} : Bag (n+3)) {s(x,z)} = ∅ at full
        simp [full] at hey
      | @first _ _ d hd after =>
        obtain ⟨w,j,hxw,hzw,hyw,hdx,hdz,hj,cover,miss⟩ :=
          choose_third hn hxy hxz hyz hd
        apply runPlan h after (triplePlan hn j hxz hxw hzw hj cover)
        · change Stable x z w (insert d {s(x,y)}) {s(x,z)}
          have hdz' : d ≠ s(x,z) := fun e => (mem_unused.mp hd).2.2 (Finset.mem_insert.mpr (.inl e))
          left
          refine ⟨Finset.mem_singleton_self _, ?_, ?_, ?_, ?_, ?_⟩
          · simp [Ne.symm hdz',Ne.symm hyz,hxy]
          · simp [Ne.symm hdx,Ne.symm hyw,hxy]
          · simp [Ne.symm hdz,Ne.symm hxz,Ne.symm hyw,Ne.symm hxw,Ne.symm hyz]
          · have fix : switch z w s(x,y) = s(x,y) := by
              simp [switch,Equiv.swap_apply_of_ne_of_ne hxz hxw,
                Equiv.swap_apply_of_ne_of_ne hyz hyw]
            have z0 := owed_fixed (switch_inv z w) fix ∅ {s(x,z)}
            have z1 := owed_step hd (switch z w)
            simpa [owed] using z1.trans (Nat.add_le_add_right z0 1)
          · exact (Finset.card_filter_le _ _).trans Finset.card_le_two
        · intro e _
          induction e using Sym2.inductionOn with
          | _ a b =>
            exact fun he => (Finset.mem_insert.mp he).elim (miss a b)
              (fun hm => avoiding (fun i => (hj i).1) s(a,b) y (Finset.mem_singleton.mp hm))

/-- Malekshahian and Spiro, Proposition 7. -/
theorem erdos_778.variants.clique_add_three {n : ℕ} (hn : 25 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 3) := clique_three (by omega) h

end Erdos778

namespace Erdos778

/-! ## From forbidden gaps to lower density -/

theorem spacing_count (S : Set ℕ)
    (h : ∀ n ≥ 3, n ∉ S → n + 1 ∈ S ∧ n + 2 ∈ S ∧ n + 3 ∈ S) (n : ℕ) :
    3 * n ≤ 4 * (S ∩ Set.Iio n).ncard + 12 := by
  let c (n : ℕ) := (S ∩ Set.Iio n).ncard
  have step (m : ℕ) (hm : m ∈ S) : c (m + 1) = c m + 1 := by
    have he : Set.Iio (m + 1) = insert m (Set.Iio m) := by
      ext i
      simp only [Set.mem_Iio, Set.mem_insert_iff]
      omega
    unfold c
    rw [he, Set.inter_insert_of_mem hm, Set.ncard_insert_of_notMem (by simp)
      ((Set.finite_Iio m).inter_of_right S)]
  -- If the next omission is fewer than three steps away, we have a stronger bound.
  -- At an omission itself the bound pays for the entire next block of four.
  have aux (m : ℕ) : ∀ i ≥ m, i ∉ S ∨ m + 3 ≤ i → 4 * m ≤ 4 * c m + i + 9 := by
    induction m with
    | zero => intros; omega
    | succ m ih =>
      intro i hi hi'
      by_cases hm : m < 3
      · omega
      by_cases hs : m ∈ S
      · have := ih i (by omega) (hi'.imp_right fun _ => by omega)
        rw [step m hs]
        omega
      have hgap : m + 4 ≤ i := by
        rcases hi' with hi' | hi'
        · obtain ⟨h₁, h₂, h₃⟩ := h m (by omega) hs
          by_contra! hlt
          have : i = m + 1 ∨ i = m + 2 ∨ i = m + 3 := by omega
          rcases this with rfl | rfl | rfl <;> contradiction
        · omega
      have hmono : c m ≤ c (m + 1) :=
        Set.ncard_le_ncard (Set.inter_subset_inter_right S (Set.Iio_subset_Iio (Nat.le_succ m)))
          ((Set.finite_Iio _).inter_of_right S)
      have := ih m le_rfl (.inl hs)
      omega
  have := aux n (n + 3) (by omega) (.inr le_rfl)
  change 3 * n ≤ 4 * c n + 12
  omega

theorem spacing_density (S : Set ℕ)
    (h : ∀ n ≥ 3, n ∉ S → n + 1 ∈ S ∧ n + 2 ∈ S ∧ n + 3 ∈ S) :
    3 / 4 ≤ S.lowerDensity := by
  simp only [Set.lowerDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
  refine le_of_forall_lt_imp_le_of_dense fun r hr => le_liminf_of_le ?_ ?_
  · apply isCoboundedUnder_ge_of_eventually_le _ (x := (1 : ℝ))
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mpr
    rw [one_mul]
    have hc : (S ∩ Set.Iio n).ncard ≤ n :=
      (Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Iio n)).trans_eq (Set.ncard_Iio_nat n)
    exact_mod_cast hc
  · obtain ⟨N, hN⟩ := exists_nat_gt (12 / (3 - 4 * r))
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn'
    have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hε := (div_lt_iff₀ (by linarith : 0 < 3 - 4 * r)).mp (hN.trans_le hnR)
    have hc : 3 * (n : ℝ) ≤ 4 * ((S ∩ Set.Iio n).ncard : ℝ) + 12 := by
      exact_mod_cast spacing_count S h n
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mpr
    linarith

end Erdos778

namespace Erdos778

/-- Every four consecutive orders beginning at three or later contain
at least three Bob wins. Taking the lower limit gives Theorem 1. -/
theorem erdos_778.variants.clique_density :
    3 / 4 ≤ {n | ¬ AliceWinsClique n}.lowerDensity := by
  apply spacing_density
  intro n hn h
  change ¬¬ AliceWinsClique n at h
  replace h := not_not.mp h
  obtain ⟨h₁, h₂⟩ := erdos_778.variants.clique_succ (by omega) h
  exact ⟨h₁, h₂, clique_three hn h⟩

end Erdos778
