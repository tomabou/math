module

public import Delta.Access

/-! Active sets are represented by orthogonal idempotents. A branch
survives if its idempotent is nonzero. The complementary mask is retained
for another pass. -/
@[expose] public section

namespace Delta
namespace SplitField
open Matrix Finset View
noncomputable section

variable {W F K : Type*} [Field F] [Field K] {l : ℕ} {v : Chart F K l}
    {Γ Δ : View W F} {S T U : W → Finset (Fin l)} {a : W × Fin l → K}

def bit (U : Finset (Fin l)) (i : Fin l) : K := if i ∈ U then 1 else 0

def Mark (v : Chart F K l) (Γ : View W F) (S : W → Finset (Fin l)) :=
  ∃ P : W → Sq F l, Γ.Mat P ∧ ∀ w, Γ.live w → v.Enc (P w) (bit (S w))

def Active (v : Chart F K l) (Γ : View W F) (S : W → Finset (Fin l)) :=
  Mark v Γ S ∧ ∀ w, Γ.live w → (S w).Nonempty

theorem Mark.mono (h : Mark v Γ S) (d : Γ ≤ Δ) : Mark v Δ S := by
  obtain ⟨P,hp,p⟩ := h
  exact ⟨P,hp.mono d,fun w hw => p w (d.1 w hw)⟩

theorem Active.mono (h : Active v Γ S) (d : Γ ≤ Δ) : Active v Δ S :=
  ⟨h.1.mono d,fun w hw => h.2 w (d.1 w hw)⟩

omit [Field F] in
theorem Restrict.refl (Γ : View W F) (S : W → Finset (Fin l)) : Restrict Γ S S := fun _ _ => Finset.Subset.refl _
theorem Restrict.mono (h : Restrict Γ S T) (d : Γ ≤ Δ) : Restrict Δ S T :=
  fun w hw => h w (d.1 w hw)
omit [Field F] in
theorem Restrict.trans (h : Restrict Γ S T) (g : Restrict Γ T U) :
    Restrict Γ S U := fun w hw => (g w hw).trans (h w hw)

theorem all_marked (v : Chart F K l) (Γ : View W F) : Mark v Γ (fun _ => univ) := by
  exact ⟨fun _ => 1,fun i j => Γ.unit i j,fun _ _ => by unfold bit; simpa using v.one⟩

theorem Mark.remove (h : Mark v Γ S) (g : Mark v Γ T) (t : Restrict Γ S T) :
    Plan raw Γ (box l) fun Δ => Mark v Δ (fun w => S w \ T w) := by
  obtain ⟨P,hp,p⟩ := h
  obtain ⟨Q,hq,q⟩ := g
  refine (minus hp hq).post fun Δ d m => ⟨_,m,?_⟩
  intro w hw
  have hv := d.1 w hw
  have e : bit (K := K) (S w \ T w) = fun i => bit (S w) i - bit (T w) i := by
    ext i
    by_cases hi : i ∈ T w
    · simp [bit,hi,t w hv hi]
    · simp [bit,hi]
  rw [e]
  exact (p w hv).sub (q w hv)

theorem Mark.inspect (h : Mark v Γ S) :
    Plan raw Γ (box l) fun Δ => (∀ w, Δ.live w → S w = ∅) ∨ Active v Δ S := by
  obtain ⟨P,hp,p⟩ := h
  refine (is_zero hp).post ?_
  rintro Δ d (z|z)
  · refine .inl ?_
    intro w hw
    have he := (p w (d.1 w hw)).eq_zero.mp (z w hw)
    exact eq_empty_iff_forall_notMem.mpr fun i hi => by simpa [bit,hi] using he i
  · refine .inr ⟨⟨P,hp.mono d,fun w hw => p w (d.1 w hw)⟩,?_⟩
    intro w hw
    apply Finset.ne_empty_iff_nonempty.mp
    intro e
    exact z w hw ((p w (d.1 w hw)).eq_zero.mpr (by simp [bit,e]))

open scoped Classical in
def select (S : W → Finset (Fin l)) (a : W × Fin l → K) (w : W) :=
  (S w).filter fun i => a (w,i) ≠ 0

open scoped Classical in
theorem mem_select (w : W) (i : Fin l) :
    i ∈ select S a w ↔ i ∈ S w ∧ a (w,i) ≠ 0 := mem_filter

theorem select_mark (h : Mark v Γ S) (ha : Access v Γ S a) :
    Plan raw Γ (2*box l+(48*box l+2*box l)) fun Δ => Mark v Δ (select S a) := by
  obtain ⟨P,hp,p⟩ := h
  obtain ⟨A,hA,e⟩ := ha
  refine (product hp hA).bind ?_
  intro Δ d hM
  refine (reciprocal hM).bind ?_
  rintro Λ f ⟨L,hL,he⟩
  refine (product (hM.mono f) hL).post ?_
  intro Θ g m
  refine ⟨_,m,?_⟩
  intro w hw
  have hw₀ := (d.trans (f.trans g)).1 w hw
  obtain ⟨x,u,z⟩ := e w hw₀
  have r := (p w hw₀).mul u
  have b := r.mul (r.reciprocal (he w (g.1 w hw)))
  have eq : bit (K := K) (select S a w) = fun i => (bit (S w) i*x i) * (bit (S w) i*x i)⁻¹ := by
    ext i
    by_cases hi : i ∈ S w
    · by_cases hz : a (w,i) = 0 <;> simp [bit,mem_select,hi,z i hi,hz]
    · simp [bit,mem_select,hi]
  rw [eq]
  exact b

def Decision (v : Chart F K l) (S : W → Finset (Fin l)) (a : W × Fin l → K)
    (Δ : View W F) :=
  (∀ w, Δ.live w → ∀ i ∈ S w, a (w,i) = 0) ∨
    ∃ T, Active v Δ T ∧ Restrict Δ S T ∧ ∀ w, Δ.live w → ∀ i ∈ T w, a (w,i) ≠ 0

theorem decision (h : Mark v Γ S) (ha : Access v Γ S a) :
    Plan raw Γ (overhead l) (Decision v S a) := by
  refine Plan.weaken ((select_mark h ha).bind ?_) (by unfold overhead; omega :
    2*box l + (48*box l+2*box l)+box l ≤ overhead l)
  intro Δ d v'
  refine v'.inspect.post ?_
  rintro Λ e (z|act)
  · refine .inl fun w hw i hi => by_contra fun hn => ?_
    have he : i ∈ select S a w := (mem_select w i).mpr ⟨hi,hn⟩
    rw [z w hw] at he
    exact notMem_empty i he
  · exact .inr ⟨select S a,act,fun w _ _ hi => ((mem_select w _).mp hi).1,
      fun w _ i hi => ((mem_select w i).mp hi).2⟩

end
end SplitField
end Delta
