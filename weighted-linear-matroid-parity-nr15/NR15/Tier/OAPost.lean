import NR15.Tier.OALookCost
/-! Updating the continuation table after installing a block of labels. -/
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

abbrev Env (F : Type) := Input F × Stack
abbrev Post (F : Type) := Env F × Local F × Output × Mem Route
def env (a : Input F) : Env F := (a,laneAt a.1.1 true)
def targets (x : Post F) :=
  if (Wires.black x.2.1.1).1 = 0 then x.1.2 else source x.1.1.1.1
def answer (x : Post F) (j : ℕ) : Route :=
  let b := run (fetch x.1.1 x.2.1 j)
  if b.1 then (true,x.2.2.1.2 (x.2.2.1.1-1-b.2)) else x.2.2.2 j
def post (x : Post F) : Mem Route :=
  Stack.spread (targets x) x.2.2.2 (answer x)

variable {a : Input F} {z : Output} {M : Mem Route}
def lanes (χ : I → Bool) (r : Local F) :=
  if (Wires.black r.1).1 = 0 then dark χ univ else univ

theorem coverage (p : Valid K h e χ f ρ a) (z : Output) (M : Mem Route) (r : Local F) :
    Stack.Lists (targets (env a,r,z,M)) ((lanes χ r).image e) := by
  unfold lanes targets
  split
  · exact p.actual.parts.1
  exact p.actual.all

def Moves (g : I → F) (A : Sequence I F) (old new : Option (Finset I)) :=
  Lost g A ∧ new = old ∨ ∃ v, Earliest g A v ∧ new = some v.2

theorem post_at (p : Valid K h e χ f ρ a) (s : Sent e h χ S A r)
    (q : Shows e h (A.map (close Y) ++ B) z) (v : PointsAll e h M P) (i : I) :
    ∃ u, Moves (K i) (A.map (close Y)) (P i) u ∧
      Points e h (post (env a,r,z,M) (e i)) u := by
  have d := (coverage p z M r).1
  by_cases n : i ∈ lanes χ r
  · rw [post,Stack.spread_on (show e i ∈ support (targets (env a,r,z,M)) from
      d.symm ▸ mem_image_of_mem e n)]
    change ∃ u, _ ∧ Points _ _ (if (run (fetch a r (e i))).1 then
      (true,z.2 (z.1-1-(run (fetch a r (e i))).2)) else M (e i)) u
    rcases run_ok (Y:=Y) p s i with ⟨t,l⟩|⟨t,m,l⟩
    · rw [t]
      exact ⟨P i,.inl ⟨l,rfl⟩,v i⟩
    rw [ite_eq_left t]
    let k := (run (fetch a r (e i))).2
    have w : k < (A.map (close Y) ++ B).length := by
      rw [List.length_append]
      exact lt_of_lt_of_le m (Nat.le_add_right ..)
    have u := q.rows k w
    rw [List.getElem_append_left m] at u
    exact ⟨_,.inr ⟨_,l,rfl⟩,rfl,u⟩
  have b : (Wires.black r.1).1 = 0 ∧ χ i ≠ true := by
    unfold lanes at n
    split at n
    · exact ⟨by assumption,fun y => n (mem_filter.mpr ⟨mem_univ _,y⟩)⟩
    exact (n (mem_univ _)).elim
  have u : e i ∉ support (targets (env a,r,z,M)) := by
    rw [d]
    intro g
    obtain ⟨k,y,w⟩ := mem_image.mp g
    exact n (p.actual.inj w ▸ y)
  rw [post,Stack.spread_off u]
  exact ⟨P i,.inl ⟨pale s p.graded i b.2 b.1,rfl⟩,v i⟩

theorem post_ok (p : Valid K h e χ f ρ a) (s : Sent e h χ S A r)
    (q : Shows e h (A.map (close Y) ++ B) z) (v : PointsAll e h M P) :
    ∃ R, Update K (A.map (close Y)) P R ∧ PointsAll e h (post (env a,r,z,M)) R := by
  choose R u w using post_at p s q v
  exact ⟨R,u,w⟩

end NR15.Tier.OA
