import NR53.TieLabMerge

/-! Deleting redundant two-coordinate layers does not split or merge owners. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Fold.ByOwner
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)

variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open scoped Classical
variable {v' : I → F} {l' : ℤ} {h' : v' j = 1} {o : ℕ}
variable {a b c : Slip F I} {xs ys zs : List (Slip F I)}

theorem strip (g : Ledger xs α π p s P₀ A₀) (o : ∀ i, s i % 2 = 1) :
    ∃ β B R, Compatible α β ∧ Ledger (broad xs) β (posted xs π) p s P₀ B ∧
      PairProduct (twos xs) R ∧ A₀ = R.trans B := by
  induction g with
  | void => exact ⟨_,_,_,.refl,.void,.nil,rfl⟩
  | pair n g h =>
    rw [empty_post]
    exact ⟨_,_,_,.refl,.pair n g h,.nil,rfl⟩
  | @merge xs ys α β π p s P₀ P₁ A₀ A₁ a b d u w x y =>
    obtain ⟨α',B,R,e,l,t,rfl⟩ := x o
    obtain ⟨β',C,S,f,m,r,rfl⟩ := y o
    have h : Confined B α.zone := e.zone ▸ l.clean.built.confined
    have i := r.inside (L:=β.zone) (fun k v => b.under k (List.mem_filter.mp v).1)
    have q : (R.trans B).trans (S.trans C) = (R.trans S).trans (B.trans C) := by
      apply LinearEquiv.ext
      intro z
      simp only [LinearEquiv.trans_apply,h.commute d i.inside i.remote]
    simp only [broad,twos,List.filter_append]
    refine ⟨_,_,_,e.both f,?_,t.append r,q⟩
    refine .merge (.adjust l o ?_) (.adjust m o ?_) (by rw [e.zone,f.zone];exact d)
      (by rw [e.zone];exact u) (by rw [f.zone];exact w)
    · rw [e.zone]
      exact fun _ v => ⟨(posted_left b.under d v).symm,rfl,rfl⟩
    rw [f.zone]
    exact fun _ v => ⟨(posted_right a.under d v).symm,rfl,rfl⟩
  | @raise xs α π p s P₀ A₀ l j v h A a b c d e y q u r ih =>
    by_cases t : Tiny α.zone
    · have z := Ledger.raise (h:=h) a b c d e y q u r
      obtain ⟨β,s₀,b₀⟩ := tiny_pair z t o
      obtain ⟨i,k,m⟩ := t
      have h₀ := (only_two (L:=α.zone) (xs:=⟨α.zone,j,p j,l,v⟩::xs) ⟨i,k,m⟩
        (z.pair_all m).1).1
      rw [h₀]
      exact ⟨β,_,_,s₀,b₀,z.pairProduct ⟨i,k,m⟩,rfl⟩
    obtain ⟨β,B,R,f,m,r₀,rfl⟩ := ih o
    have g := Ledger.raise (A:=A) (h:=h) m b (f.zone.symm ▸ c) d e
      (by rw [f.zone];exact y) (fun i k b => q i k (f.cross b))
      (by rw [f.zone];exact u) (by rw [f.zone];exact r)
    rw [f.zone] at g
    unfold posted
    simp only [broad,twos,List.filter_cons,tiny,t,decide_false,Bool.not_false,
      Bool.false_eq_true,↓reduceIte]
    exact ⟨_,_,_,f.lift,g,r₀,rfl⟩
  | @adjust xs α π p s π' q t P₀ A₀ old odd eq ih =>
    obtain ⟨β,B,R,f,m,r,rfl⟩ := ih odd
    refine ⟨_,_,_,f,.adjust m odd ?_,r,rfl⟩
    rw [f.zone]
    intro i v
    exact ⟨by rw [posted,posted,(eq i v).1],(eq i v).2⟩

end NR53.Wedge.Spin.Fold.ByOwner
