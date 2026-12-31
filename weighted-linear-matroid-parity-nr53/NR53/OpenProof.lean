import NR53.OpenJump

/-! The zero-length release condition follows from the two local
price invariants and identical raw outputs. It does not require a
fresh decomposition of the old child contact matrix. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
section
open Matrix Finset Module Skew Skew.Hubs Classical
variable {F I : Type} [Field F] [DecidableEq I]
  {p s r : I → ℤ} {j : I} {L : Set I} {a : ℤ} {P Q : FamilyOut F I}
  {x y : Ext F (I → F)} {X : Set (Ext F (I → F))}

theorem focus_span (j : I) (L : Set I) (h : x ∈ Submodule.span F (stars F j L)) :
    focus j x = x := by
  induction h using Submodule.span_induction with
  | mem _ m =>
    rcases m with rfl|⟨i,_,_,rfl⟩
    · exact focus_empty _
    · simpa only [or_true,ite_true,term,word,mul_one,basisElt]
        using focus_pair (F := F) j i j
  | zero => exact map_zero _
  | add _ _ _ _ u v => rw [map_add,u,v]
  | smul _ _ _ u => rw [map_smul,u]

theorem releases [Fintype I] (old : Realizes (stretch p j a) s P (stars F j L))
    (now : Realizes p s Q X) (same : Raw P = Raw Q)
    (place : ∀ x ∈ X, OnAxes L x)
    (even : ∀ x ∈ X, ∃ b, Exposure 0 s 0 b x x ∧ b % 2 = 0)
    (o : ∀ i, s i % 2 = 1) (pos : 0 < a) (held : j ∈ L)
    (price : ∀ i ∈ L, r i = if j = i then 1 else -1) :
    Submodule.span F (stars F j L) ≤ Submodule.span F (leadingSet r X) := by
  have m : Submodule.span F (stars F j L) ≤
      Submodule.map (focus j) (Submodule.span F (tightSet Q)) := by
    rw [← old.span]
    apply Submodule.span_le.mpr
    rintro z ⟨w,b,x,h⟩
    have f : focus j z = z := focus_span j L (by
      rw [← old.span]; exact Submodule.subset_span ⟨_,_,_,h⟩)
    obtain ⟨d,y,g⟩ := (show Raw Q w x by rw [← same]; exact ⟨_,_,h⟩)
    obtain ⟨e,v⟩ := now.bound g
    refine ⟨y,Submodule.subset_span ⟨_,_,_,g⟩,?_⟩
    have q := (e.stretch_part o v j pos).forget_side.focus_unique
      (old.bound h).1.forget_side j
    rwa [focus_fixed,f] at q
  rw [now.span] at m
  refine m.trans ?_
  rw [Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨z,h,rfl⟩
  obtain ⟨_,v,d⟩ := even z h
  exact Submodule.subset_span ⟨_,h,open_grade v o d (place z h) held price⟩

end

/-! Supplies the support and parity hypotheses of the local release
lemma for the actual child option sets. -/
section
open Matrix Finset Module Skew
variable {F I H G : Type} [Field F] [Fintype I] [DecidableEq I]
  {a : I → G} {A B : Form F (I → F)} {c d z : I → F}
  {x y : Ext F (I → F)}
variable {U V : Type} {D : Family F I U} {R : Hubs D H}
  {C : Family F I V} {S : Hubs C G} {f : H → G}
variable {p s : I → ℤ} {u r : ℤ} {k : I → I} {b : I → F}
  {L M : (I → F) →ₗ[F] (I → F)}
open Skew.Hubs
variable {q : SplitForm S.ofAxis A B} {l : Opening R S}
  {P : H → FamilyOut F I} {t : G}

omit [Fintype I] in
theorem Compatible.keep_side (h : Compatible p s A B) : Compatible 0 s B B := by
  intro i
  refine ⟨?_,fun j => by simp⟩
  intro j e
  refine ⟨le_rfl,?_⟩
  have v := (h i).tight j
  split at v
  · exact ((h i).lower _ (v ▸ e)).2
  · exact (e v).elim

omit [Fintype I] in
theorem OnAxes.shear {T : Set I} (h : OnAxes T x)
    (d : ∀ i, L (axis F i) = axis F i + b i • axis F (k i))
    (e : ∀ i ∈ T, k i ∈ T) : OnAxes T (push L x) := by
  induction h with
  | unit => rw [map_one]; exact .unit
  | zero => rw [map_zero]; exact .zero
  | add _ _ v m => rw [map_add]; exact v.add m
  | scale _ _ v => rw [map_smul]; exact v.scale _
  | @left x i m _ v =>
    rw [map_mul,basisElt,push_gen,d,map_add,map_smul,add_mul,smul_mul_assoc]
    exact (v.left m).add ((v.left (e _ m)).scale _)

theorem Opening.even (h : x ∈ Opening.pieces l f t)
    (v : SplitForm.Exact p s q l) (o : ∀ i, s i % 2 = 1) :
    ∃ d, Exposure 0 s 0 d x x ∧ d % 2 = 0 := by
  obtain ⟨y,m,rfl⟩ := h
  obtain ⟨d,h,e⟩ := Mix.even_price m o
  exact ⟨d,(h.contract v.contact.keep_side).transport (fun i => (v.price i).tight_weight),e⟩

theorem Opening.support (h : x ∈ Opening.pieces l f t)
    (par : ∀ i, f (R.ofAxis i) = S.ofAxis i)
    (d : ∀ i, l.lift (axis F i) = axis F i + b i • axis F (S.hub (S.ofAxis i))) :
    OnAxes {i | S.ofAxis i = t} x := by
  obtain ⟨y,m,rfl⟩ := h
  have a : OnAxes {i | S.ofAxis i = t} y :=
    Mix.owned m (fun i e => (par i).symm.trans e)
  apply (a.contract _).shear (k := fun i => S.hub (S.ofAxis i)) d
  exact fun i e => (S.own _).trans e

theorem Opening.discharge {Q : FamilyOut F I} {a : ℤ} {w : I → ℤ}
    (par : ∀ i, f (R.ofAxis i) = S.ofAxis i)
    (d : ∀ i, l.lift (axis F i) = axis F i + b i • axis F (S.hub (S.ofAxis i)))
    (v : SplitForm.Exact p s q l) (y : Shape R p s P)
    (o : ∀ i, s i % 2 = 1) (pos : 0 < a)
    (old : Realizes (stretch p (S.hub t) a) s Q (virtuals S t))
    (same : Raw Q = Raw (SplitForm.emit q l P f t))
    (price : ∀ i, S.ofAxis i = t → w i = if S.hub t = i then 1 else -1) :
    Submodule.span F (stars F (S.hub t) {i | S.ofAxis i = t}) ≤
      Submodule.span F (leadingSet w (Opening.pieces l f t)) := by
  rw [leaves_set] at old
  exact releases old (SplitForm.realized v y f t) same (fun _ h => Opening.support h par d)
    (fun _ h => Opening.even h v o) o pos (S.own _) price

end

end NR53.Wedge
