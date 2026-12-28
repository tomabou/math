import GMP.Queries.Stack.Device

/-!
# Building layer guarantees from the child contracts
-/

namespace GMP.Queries.Stack

open GMP.Cost GMP.Structures.Mutations Keys.Index Net
open Anchor (Item Guide Tuple)
open Keys (Bit)

variable {A Z Y S I : Type} {a d : ℕ} {D : Code A Z Y a d}
  {H : Device (Item A) S Z I} {rate : ℕ → ℕ}
  {k : Terms} {E : Bridge.Config} {g : Guide A d}
  {z : Z} {P : Item A → Prop} {h : Status (Item A) S}

structure Valid (D : Code A Z Y a d) (E : Bridge.Config) (g : Guide A d)
    (k : Terms) (z : Z) (P : Item A → Prop) : Prop where
  pos : 0 < E.F
  header : Sized D.header z E k.header
  init : Provides D.supply D.blank z E P g k.supply
  scans : Anchor.Bounded g.fuel g.C g.H k.branch k.factor

theorem Valid.runs (v : Valid D E g k z P) (w : Works (viewTest D.test) rate)
    (child : Runs H h z P) (size : h.M = E.capacity a) (pay : h.cost.retire.each ≤ k.bypass) :
    Runs (attach D H) (status D E g k (rate E.h) h) z P := by
  obtain ⟨reserve,wake,retire,update⟩ := child
  unfold Status.off at wake retire
  rw [size] at reserve wake retire update
  exact ⟨prepare_spec w v.header reserve D.blank,
    begin_spec w v.pos v.init v.scans (le_refl (k.branch*k.unit)) k.bypass wake,
    end_spec w v.pos retire pay D.blank g _,
    both_spec (drive_spec w v.pos D.blank update g _ _)⟩

theorem answers {r : Item A → Bit} {y : Y} {i : I}
    {test : ℕ → Item A × Tuple (d+1) → Y → Bit}
    (w : Works (viewTest D.test) rate) (pos : 0 < E.F) (cover : E.N ≤ E.F^a)
    (reports : Net.reports a D.test test) (ok : g.answers P r (fun e => test E.h e y))
    (check : Evaluates D.read z P r k.inspect) (child : Answers H h z P i r)
    (size : h.M = E.capacity a) :
    Answers (attach D H) (status D E g k (rate E.h) h) z P (y,i) r := by
  unfold Answers at child
  rw [size] at child
  exact search_spec w pos cover reports ok check child D.blank _ _

theorem same_dormant {k' : Terms} {g' : Guide A d} {r r' : ℕ}
    {l : Status (Item A) S} (eq : h.dormant = l.dormant) :
    (status D E g k r h).dormant = (status D E g' k' r' l).dormant :=
  congrArg (dormant E D.test) eq

end GMP.Queries.Stack
