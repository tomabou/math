module

public import Delta.Pass

/-! Splitting and rerunning. A completed path eliminates at least one
root. Every returned answer comes from a real path, and every root is
accounted for by a completed path, even on a singular instance. -/
@[expose] public section

namespace Delta
namespace SplitField
open Matrix Finset View
noncomputable section

variable {W F K Y : Type*} [Field F] [Field K] {l : ℕ} {r : Rate}
    {v : Chart F K l} {Γ : View (W × Fin l) K} {Δ : View W F}
    {S : W → Finset (Fin l)} {P : View (W × Fin l) K → Prop} {n : ℕ}

theorem Tracks.shrink (h : Tracks v Γ Δ S) {Θ : View W F} (d : Δ ≤ Θ)
    {T} (t : Restrict Θ S T) : Tracks v Γ Θ T :=
  ⟨fun w hw i hi => h.live w (d.1 w hw) i (t w hw hi),fun _ hx => (h.has _ hx).cut d t⟩

def Covers (S : W → Finset (Fin l)) (R : W × Fin l → Y → Prop) (k : ℕ) (Δ : View W F) :=
  ∃ o : List Y, o.length ≤ k ∧ ∀ w, Δ.live w →
    (∀ y ∈ o, ∃ i ∈ S w, R (w,i) y) ∧ (∀ i ∈ S w, ∃ y ∈ o, R (w,i) y)

def runCost (l n k : ℕ) := (2*box l + overhead l*n)*k

omit [Field F] in
theorem cover_empty {R : W × Fin l → Y → Prop} {k : ℕ}
    (h : ∀ w, Δ.live w → S w = ∅) : Covers S R k Δ :=
  ⟨[],by simp,fun w hw => by simp [h w hw]⟩

theorem cover (p : Plan r Γ n P) (m : Square F r) (R : W × Fin l → Y → Prop)
    (endp : ∀ Λ, P Λ → ∃ y, ∀ u, Λ.live u → R u y)
    (k : ℕ) (st : Tracks v Γ Δ S) (hs : Mark v Δ S)
    (b : ∀ w, Δ.live w → (S w).card ≤ k) :
    Plan raw Δ (runCost l n k) (Covers S R k) := by
  induction k generalizing Δ S with
  | zero =>
    exact Plan.pure (cover_empty fun w hw => card_eq_zero.mp (Nat.eq_zero_of_le_zero (b w hw)))
  | succ k ih =>
    have cost : runCost l n (k+1) = box l + (overhead l*n + (box l+runCost l n k)) := by
      unfold runCost; ring
    rw [cost]
    refine hs.inspect.bind ?_
    rintro Θ d (z|act)
    · exact Plan.pure (cover_empty z)
    refine (run_pass p m (st.shrink d (Restrict.refl _ _)) act).bind ?_
    rintro Ξ e ⟨T,hT,t,Λ,hΛ,seen⟩
    obtain ⟨y,hy⟩ := endp _ hΛ
    refine ((act.1.mono e).remove hT.1 t).bind ?_
    intro Ψ f mask
    have dec (w) (hw : Ψ.live w) : (S w \ T w).card ≤ k := by
      have hw' := f.1 w hw
      rw [card_sdiff_of_subset (t w hw')]
      have ht := card_pos.mpr (hT.2 w hw')
      have hb := b w ((d.trans e).1 w hw')
      omega
    have smaller := st.shrink ((d.trans e).trans f)
      (T := fun w => S w \ T w) (fun _ _ => sdiff_subset)
    refine (ih smaller mask dec).post ?_
    rintro Ω g ⟨o,ho,h⟩
    refine ⟨y :: o,by simpa using ho,?_⟩
    intro w hw
    have hw' := (f.trans g).1 w hw
    have hit (i) (hi : i ∈ T w) := hy (w,i) (seen w hw' i hi)
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · obtain ⟨i,hi⟩ := hT.2 w hw'
        exact ⟨i,t w hw' hi,hit i hi⟩
      obtain ⟨i,hi,ok⟩ := (h w hw).1 a ha
      exact ⟨i,sdiff_subset hi,ok⟩
    · intro i hi
      by_cases ht : i ∈ T w
      · exact ⟨y,List.mem_cons_self,hit i ht⟩
      obtain ⟨a,ha,ok⟩ := (h w hw).2 i (mem_sdiff.mpr ⟨hi,ht⟩)
      exact ⟨a,List.mem_cons_of_mem _ ha,ok⟩

theorem simulate (p : Plan r Γ n P) (m : Square F r) (R : W × Fin l → Y → Prop)
    (endp : ∀ Λ, P Λ → ∃ y, ∀ u, Λ.live u → R u y)
    (st : Tracks v Γ Δ (fun _ => univ)) :
    Plan raw Δ (runCost l n l) (Covers (fun _ => univ) R l) :=
  cover p m R endp l st (all_marked _ _) (fun _ _ => by simp)

end
end SplitField
end Delta
