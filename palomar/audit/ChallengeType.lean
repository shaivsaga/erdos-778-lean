module

import Challenge
meta import Lean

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
  let info ← Lean.getConstInfo `Erdos778.erdos_778.variants.clique_succ
  Lean.logInfo m!"Erdos778.erdos_778.variants.clique_succ : {info.type}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `Erdos778.erdos_778.variants.clique_add_three
  Lean.logInfo m!"Erdos778.erdos_778.variants.clique_add_three : {info.type}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `Erdos778.erdos_778.variants.clique_density
  Lean.logInfo m!"Erdos778.erdos_778.variants.clique_density : {info.type}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `Erdos778.clique_three
  Lean.logInfo m!"Erdos778.clique_three : {info.type}"
