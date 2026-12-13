/-
Copyright 2026 The Formal Conjectures Authors.
Adapted for standalone verification by Markus Pattung in 2026.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.Order.Field
meta import Lean

@[expose] public section

set_option linter.unusedVariables false

open Filter

namespace Set

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

end Set

namespace Erdos778

abbrev boardEdges (n : ℕ) : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset

def FirstWins (n p q : ℕ) (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) :
    ℕ → Bool → Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop
  | 0, _, red, blue => win red blue
  | fuel + 1, firstToMove, red, blue =>
    let free := boardEdges n \ (red ∪ blue)
    if free = ∅ then win red blue
    else if firstToMove then
      ∃ S ⊆ free, S.card = min p free.card ∧ FirstWins n p q win fuel false (red ∪ S) blue
    else
      ∀ S ⊆ free, S.card = min q free.card → FirstWins n p q win fuel true red (blue ∪ S)

def BiasedFirstWins (n p q : ℕ)
    (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) : Prop :=
  FirstWins n p q win (boardEdges n).card true ∅ ∅

abbrev graphOf {n : ℕ} (s : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n)))

def AliceWinsClique (n : ℕ) : Prop :=
  BiasedFirstWins n 1 1 fun red blue ↦ (graphOf blue).cliqueNum < (graphOf red).cliqueNum

end Erdos778

namespace ReferenceClaims

def claim1 (_ :
    ∀ {n : ℕ} (hn : 2 ≤ n) (h : Erdos778.AliceWinsClique n), ¬ Erdos778.AliceWinsClique (n + 1) ∧ ¬ Erdos778.AliceWinsClique (n + 2)
    ) : Unit := ()

def claim2 (_ :
    ∀ {n : ℕ} (hn : 25 ≤ n) (h : Erdos778.AliceWinsClique n), ¬ Erdos778.AliceWinsClique (n + 3)
    ) : Unit := ()

def claim3 (_ :
    3 / 4 ≤ Set.lowerDensity {n | ¬ Erdos778.AliceWinsClique n}
    ) : Unit := ()

def claim4 (_ :
    ∀ {n : ℕ} (hn : 3 ≤ n) (h : Erdos778.AliceWinsClique n), ¬ Erdos778.AliceWinsClique (n + 3)
    ) : Unit := ()

end ReferenceClaims

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Set.lowerDensity
  Lean.logInfo m!"Set.lowerDensity : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Erdos778.FirstWins
  Lean.logInfo m!"Erdos778.FirstWins : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Erdos778.BiasedFirstWins
  Lean.logInfo m!"Erdos778.BiasedFirstWins : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `Erdos778.AliceWinsClique
  Lean.logInfo m!"Erdos778.AliceWinsClique : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim1
  Lean.logInfo m!"Erdos778.erdos_778.variants.clique_succ : {info.type.bindingDomain!}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim2
  Lean.logInfo m!"Erdos778.erdos_778.variants.clique_add_three : {info.type.bindingDomain!}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim3
  Lean.logInfo m!"Erdos778.erdos_778.variants.clique_density : {info.type.bindingDomain!}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim4
  Lean.logInfo m!"Erdos778.clique_three : {info.type.bindingDomain!}"
