import NR53.ZeroSlack

/-! A family records (cost, side imbalance, full output, tight
output). Products always use distinct parts. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I J U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {A : Matrix I I F}

abbrev FamilyOut (F I : Type) [Field F] := ℤ → ℤ → Ext F (I → F) → Ext F (I → F) → Prop

def tightSet (P : FamilyOut F I) := {y | ∃ w b x, P w b x y}

structure Realizes (p s : I → ℤ) (P : FamilyOut F I) (V : Set (Ext F (I → F))) : Prop where
  empty : P 0 0 1 1
  bound : ∀ {w b x y}, P w b x y → Exposure p s w b x y ∧ b % 2 = 0
  span : Submodule.span F (tightSet P) = Submodule.span F V

inductive Join (P : H → FamilyOut F I) : Set H → FamilyOut F I
  | empty (S : Set H) : Join P S 0 0 1 1
  | take {S : Set H} {h : H} {w b u d : ℤ} {x y z t : Ext F (I → F)} :
      h ∈ S → P h w b x y → Join P (S \ {h}) u d z t →
      Join P S (w+u) (b+d) (x*z) (y*t)

variable {p s : I → ℤ} {P : H → FamilyOut F I} {S : Set H} {w b : ℤ}
  {x y : Ext F (I → F)}

omit [Fintype I] [DecidableEq I] in
theorem Join.mix (a : Join P S w b x y) : Mix (fun h => tightSet (P h)) S y := by
  induction a with
  | empty => exact .empty _
  | take u q _ e => exact .take u ⟨_,_,_,q⟩ e

omit [Fintype I] [DecidableEq I] in
theorem Mix.lift (a : Mix (fun h => tightSet (P h)) S y) : y ∈ tightSet (Join P S) := by
  induction a with
  | empty => exact ⟨_,_,_,.empty _⟩
  | take u q _ e =>
    obtain ⟨w,b,x,t⟩ := q
    obtain ⟨r,d,z,v⟩ := e
    exact ⟨_,_,_,.take u t v⟩

omit [Fintype I] [DecidableEq I] in
theorem join_span (P : H → FamilyOut F I) (S : Set H) :
    Submodule.span F (tightSet (Join P S)) = blends F (fun h => tightSet (P h)) S := by
  unfold blends
  congr 1
  ext y
  exact ⟨by rintro ⟨_,_,_,g⟩; exact g.mix,fun a => Mix.lift a⟩

omit [Fintype I] in
theorem Join.bound {V : H → Set (Ext F (I → F))}
    (a : Join P S w b x y) (e : ∀ h ∈ S, Realizes p s (P h) (V h)) :
    Exposure p s w b x y ∧ b % 2 = 0 := by
  induction a with
  | empty => exact ⟨.nil,rfl⟩
  | take u q _ ih =>
    obtain ⟨v,r⟩ := (e _ u).bound q
    obtain ⟨z,d⟩ := ih (fun _ h => e _ h.1)
    exact ⟨v.product z,by omega⟩

def transfer (P : FamilyOut F I) (L N : Ext F (I → F) →ₗ[F] Ext F (I → F)) :
    FamilyOut F I := fun w b x y => ∃ z t, P w b z t ∧ L z = x ∧ N t = y

omit [Fintype I] [DecidableEq I] in
theorem transfer_set (B : FamilyOut F I) (L N : Ext F (I → F) →ₗ[F] Ext F (I → F)) :
    tightSet (transfer B L N) = N '' tightSet B := by
  ext y
  constructor
  · rintro ⟨w,b,x,z,t,u,_,rfl⟩; exact ⟨t,⟨w,b,z,u⟩,rfl⟩
  · rintro ⟨t,⟨w,b,z,u⟩,rfl⟩; exact ⟨w,b,_,z,t,u,rfl,rfl⟩

end NR53.Wedge
