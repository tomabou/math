import NR15.Tier.OABranch
/-! A minimum nonzero schedule output witnesses the first successful
probe in the label-extended block. -/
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

variable {a : Input F}

def nonzero (g : I → F) (A : Sequence I F) : Set ℕ :=
  {j | ∃ u : j < A.length, g ⬝ᵥ A[j].1 ≠ 0}

theorem leads_run (p : Valid K h e χ f ρ a) (s : Sent e h χ S A r) (i : I) :
    Leads (nonzero (K i) (A.map (close Y))) (fun k => A.length - k)
      (run (fetch a r (e i))) := by
  let x := fetch a r (e i)
  let b := mark x (Wires.evaluate (wires x).1 x.2.2)
  have d : nonzero (K i) (A.map (close Y)) =
      {j | ∃ k < reads x, arg x k = j ∧ b j = true} := by
    ext j
    constructor
    · rintro ⟨m,n⟩
      rw [List.getElem_map] at n
      have z := skew_color p.graded s i j (by simpa using m) n
      obtain ⟨k,w,q⟩ := (address p s i j).mpr ⟨by simpa using m,z⟩
      exact ⟨k,w,q,(norm p s i j (by simpa using m) z).mpr n⟩
    rintro ⟨k,w,q,t⟩
    obtain ⟨u,v⟩ := (address p s i j).mp ⟨k,w,q⟩
    refine ⟨by simpa,?_⟩
    rw [List.getElem_map]
    exact (norm p s i j u v).mp t
  have j : prefer x = fun k => A.length - k := by
    funext k
    exact congrArg (· - k) s.size
  rw [d,← j]
  exact scan_leads _ _ _ _

theorem decisive {b : Index} (q : Leads (nonzero g A) (fun k => A.length - k) b) :
    (b.1 = false ∧ Lost g A) ∨
      b.1 = true ∧ ∃ t : b.2 < A.length, Earliest g A A[b.2] := by
  by_cases v : b.1 = true
  · obtain ⟨u,z⟩ := q.1 v
    refine .inr ⟨v,u,A.take b.2,A.drop (b.2+1),Flag.Ordered.TF.split ⟨b.2,u⟩,?_,z⟩
    intro w m
    obtain ⟨k,r,rfl⟩ := List.mem_take_iff_getElem.mp m
    have l := lt_of_lt_of_le r (min_le_left ..)
    by_contra a
    have t : A.length - k ≤ A.length - b.2 := (q.2 k ⟨by omega,a⟩).2
    omega
  refine .inl ⟨by simpa using v,?_⟩
  intro w m
  obtain ⟨k,r,rfl⟩ := List.mem_iff_getElem.mp m
  by_contra a
  exact v (q.2 k ⟨r,a⟩).1

theorem run_ok (p : Valid K h e χ f ρ a) (s : Sent e h χ S A r) (i : I) :
    let b := run (fetch a r (e i))
    let D := A.map (close Y)
    (b.1 = false ∧ Lost (K i) D) ∨ b.1 = true ∧ ∃ t : b.2 < D.length, Earliest (K i) D D[b.2] :=
  decisive (by rw [List.length_map]; exact leads_run p s i)

theorem pale (s : Sent e h χ S A r) (g : Graded K χ Bool.not) (i : I)
    (d : χ i ≠ true) (w : (Wires.black r.1).1 = 0) :
    Lost (K i) (A.map (close Y)) := by
  intro v m
  obtain ⟨v,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨j,t,rfl⟩ := List.mem_iff_getElem.mp u
  by_contra n
  have y := (skew_color g s i j t n).resolve_left d
  obtain ⟨k,b,_⟩ := s.dark.exists (mem_filter.mpr
    ⟨mem_range.mpr (s.size.symm ▸ t),y⟩)
  omega

end NR15.Tier.OA
