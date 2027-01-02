import NR15.Tier.OAPostCost
/-! Uniform supplier for local labels and continuation updates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open NR15.Run RangeCheck
open NR15.Root.Flag.Wires (Result Mono)
variable {e : I → ℕ} {χ : I → Bool} {m n q : ℕ}

open NR15.Flag.Ordered.TF (emitted)
variable {r : Local F} {P R : Routes I} {w : Sequence S F}

variable {Z₀ t : ℝ} {a : Input F} {z : State}

abbrev Tx (F : Type) := Env F × State × Local F × Stack
def aug (x : Tx F) : Aug F := (x.2.1.1,x.2.2.2,x.2.2.1)
def stage (x : Tx F) (o : Output) : Post F := (x.1,x.2.2.1,o,x.2.1.2)
def Deliver : Row (Tx F) State :=
  fun x y t => 1 ≤ t ∧ Glue (aug x) y.1 t ∧ Posting (stage x y.1) y.2 t

theorem pay_deliver : Bill F (Deliver (F:=F)) := by
  apply Bill.uniform
  intro J x y t h
  have u : Budget t := fun i => (h i).1
  have b : Paid F x (fun i => (y i).1) t :=
    ((show Fixed F (aug (F:=F)) by unfold aug; circuit).paid x u).seq
      (pay_glue.paid fun i => (h i).2.1)
  let d := fun z : Tx F × Output => stage z.1 z.2
  exact b.pair (((Paid.input.pair b).thenFixed (show Fixed F d by unfold d; circuit) u).seq
    (pay_post.paid fun i => (h i).2.2))

theorem deliver (p : Valid K h e χ f ρ a) (d : Covers χ S Z₀ t)
    (w : Bound r Z₀ #S #(dark χ S) (2 * #(dark χ S) + 2))
    (s : Sent e h χ S A r) (o : Shows e h B z.1) (v : PointsAll e h z.2 P)
    {l : Stack} (b : Stack.Lists l (arms e h Y)) (u : Disjoint S Y) :
    ∃ z' R, Deliver (env a,z,r,l) z' t ∧ Update K (A.map (close Y)) P R ∧
      Shows e h ((A.map (close Y)) ++ B) z'.1 ∧ PointsAll e h z'.2 R := by
  have j := glue_ok o b p.actual.inj s u
  obtain ⟨R,q,y⟩ := post_ok p s j v
  exact ⟨(glue z.1 l r,post (env a,r,glue z.1 l r,z.2)),R,⟨d.one,d.glue w l,posting (z:=glue z.1 l r) (M:=z.2) p d w⟩,q,j,y⟩

structure Sealed (K : Matrix I I F) (h : I → I) (e : I → ℕ)
    (f : I → F) (ρ : I → ℕ) (T : Finset I) (z : State) : Prop where
  built : ∃ B P, Ready K h T f ρ B P ∧ Shows e h B z.1 ∧ PointsAll e h z.2 P

theorem trivial_update (K : Matrix I I F) (P : Routes I) : Update K [] P P :=
  fun _ => .inl ⟨by simp [Lost],rfl⟩

theorem routed (w : Ready K h T f ρ B P) (u : P i = some Y) : Y ⊆ T := by
  obtain ⟨_,g⟩ := w
  have s := g.next i
  rw [u,Probe] at s
  exact s.1.sub

theorem Points.enabled {r : Route} {u : Option (Finset I)} (p : Points e h r u) :
    r.1 = true ↔ u ≠ none := by
  cases u with
  | none => simp [show r.1 = false from p]
  | some => rw [Points] at p; simp [p.1]

end NR15.Tier.OA
