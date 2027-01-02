import NR15.Root.ShiftFees

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

theorem Good.chain (g : Good X x) (a : Col F) : ∃ P, Chain X x.cols a P :=
  chain_ex g.2.board.open_.dag g.2.board.open_.sub (Subset.refl _) _

theorem Good.replay (g : Good X x) (i j : ℕ) : ∃ P, Replay X x.cols i j P := by
  have aux {c : Col F} {P : Finset ℕ} (p : Chain X x.cols c P) :
      ∀ l, x.cols l = c → ∃ Q, Replay X x.cols i l Q := by
    induction p with
    | done h =>
      rintro l rfl
      exact ⟨_,.endAt (fun _ m _ => h _ m)⟩
    | @step a k P m n u _ ih =>
      rintro l rfl
      by_cases t : i ≤ k
      · obtain ⟨Q,q⟩ := ih k rfl
        exact ⟨_,.more ⟨m,n,u⟩ t q⟩
      exact ⟨_,.endAt (fun _ m h => u _ m ((not_le.mp t).trans_le h))⟩
  obtain ⟨_,u⟩ := g.chain (x.cols j)
  exact aux u j rfl

theorem Good.appeal (g : Good X x) (m : i ∈ x.named) (v : j ∈ x.named)
    (d : x.link j < x.link i) : ∃ P Q, Appeal X x i j P Q := by
  obtain ⟨P,p⟩ := g.replay (x.link i) i
  obtain ⟨Q,q⟩ := g.replay (x.link j) j
  exact ⟨P,Q,g,m,v,d,p,q⟩

theorem Good.loud (g : Good X x) (p : Aim X a b k) (q : Present (normal X) b) :
    ∃ Z L, Loud X x.cols a b k x.live Z L := by
  obtain ⟨P,u⟩ := g.chain b
  obtain ⟨Q,v⟩ := g.chain (x.cols k)
  obtain ⟨Z,L,w⟩ := sweep_exists F (touched a b k) (alternative b k P Q) x.live
  exact ⟨Z,L,p,q,P,Q,u,v,w⟩

variable (h₀ : Appeal X x i j P Q)
include h₀

theorem Appeal.silent (m : ¬ Present (normal X) (residue X x i j r)) :
    ∃ Z L, Silent X x.cols (lo x j) (residue X x i j r)
      (tag x i j r) x.live Z L := by
  obtain ⟨P,u⟩ := h₀.good.chain (lo x j)
  obtain ⟨Z,L,w⟩ := sweep_exists F (fun l => residue X x i j r l ≠ 0) (directOut P) x.live
  refine ⟨Z,_,h₀.lo_live,fun l t => by_contra fun v => m ⟨l,t,v⟩,?_,P,L,u,w,rfl⟩
  have q : 1 ∉ cell X x.link (x.link j) :=
    fun p => h₀.good.2.board.one (mem_cell.mp p).1
  rw [residue,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hi,Symbol.outside q]
  rfl

theorem Appeal.peak :
    ∃ k ∈ normal X,
      Ends (normal X) (hi X x i j) (lo x j) k ∧
      (hi X x i j k ≠ 0 ∨ lo x j k ≠ 0) := by
  classical
  let S := (normal X).filter fun k => hi X x i j k ≠ 0 ∨ lo x j k ≠ 0
  have u : S.Nonempty := by
    obtain ⟨l,m,t⟩ := h₀.lo_live
    exact ⟨l,mem_filter.mpr ⟨m,.inr t⟩⟩
  obtain ⟨a,b⟩ := mem_filter.mp (S.max'_mem u)
  refine ⟨_,a,?_,b⟩
  intro l m d
  have q : ¬(hi X x i j l ≠ 0 ∨ lo x j l ≠ 0) :=
    fun v => d.not_ge (le_max' S l (mem_filter.mpr ⟨m,v⟩))
  simpa using q

theorem Appeal.select :
    (∃ Z L r, Silent X x.cols (lo x j) (residue X x i j r) (tag x i j r) x.live Z L) ∨
    ∃ k Z L,
      Loud X x.cols (hi X x i j) (lo x j) k x.live Z L ∨
      ∃ r, Loud X x.cols (lo x j) (residue X x i j r) k x.live Z L := by
  obtain ⟨k,m,s,q⟩ := h₀.peak
  by_cases t : lo x j k = 0
  · obtain ⟨_,_,u⟩ := h₀.good.loud (Aim.direct s m (q.resolve_right (by simp [t])) t)
      h₀.lo_live
    exact .inr ⟨_,_,_,.inl u⟩
  let r := hi X x i j k / lo x j k
  have d := Aim.subtract s m t (show hi X x i j k = r * lo x j k from (div_mul_cancel₀ _ t).symm)
  by_cases p : Present (normal X) (residue X x i j r)
  · obtain ⟨_,_,u⟩ := h₀.good.loud d p
    exact .inr ⟨_,_,_,.inr ⟨r,u⟩⟩
  obtain ⟨_,_,u⟩ := h₀.silent p
  exact .inl ⟨_,_,_,u⟩

end Sheet
end Symbol
end NR15.Root.Flag
