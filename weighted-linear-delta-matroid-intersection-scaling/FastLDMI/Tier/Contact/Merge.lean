import FastLDMI.Tier.Contact.Upper

/-! # All recorded contacts agree with the complete serial schedule -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Contact
open Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}
  {Y₀ Y₁ Y₂ P Q L₀ L₁ E₀ : Sq K m}
  {v : Visible.Inputs K m k} {c : Fin m → Prop} {J : Matrix (Fin m) (Fin m) (Option K)}


open TimeSplit

def cut (t : Policy) (e : V ≃ Fin m) (F : Jobs V K k)
    (o : Adapt.Output K k m) (A : Sq K m) :=
  chronology t e F o A k le_rfl

def merged (J : Record K m) (A : Sq K m) : Sq K m :=
  Matrix.of fun i j => (J i j).getD (A i j)

variable {U : Sweep.Tables K k m}

theorem cut_alt (t : Policy) (e : V ≃ Fin m) (F : Jobs V K k)
    (o : Adapt.Output K k m) (a : Alt P) : Alt (cut t e F o P).1 := by
  rw [cut,fst_chronology]
  exact up_alt _ _ a _

theorem late_contact (d : Regular t F) (g : Sound z e D o) (a : Alt P)
    (u : Sweep.Correct (scheme t e F o) o.hub (Reform.zones e F) (cut t e F o P).1 U)
    (h : Meets e F i j n) (p : ∀ β : Fin k, tiny t F β → β.val < n) :
    U.contacts i j = (canonical o P (Reform.zones e F)).contacts i j := by
  rw [u.get g.restricted h,get g a h,current g (cut_alt t e F o a) u h.1,cut,done_tiny h.1 p,
    (Pass.separate_high d (post o)).up (t:=post o) (by
      intro i w; by_cases v : high t F i <;> simp [Pass.keep,tiny,v]) h.1]

theorem merge_eq (d : Regular t F) (g : Sound z e D o) (a : Alt P)
    (u : Sweep.Correct (scheme t e F o) o.hub (Reform.zones e F) (cut t e F o P).1 U) :
    merged (cut t e F o P).2 U.contacts =
      (canonical o P (Reform.zones e F)).contacts := by
  ext i j
  obtain ⟨n,h,w⟩ := first z e i j
  by_cases v : ∀ α : Fin k, α.val = n → high t F α
  · obtain ⟨q,p⟩ := late d o P h v
    simp only [merged,Matrix.of_apply,cut,q,Option.getD_none,late_contact d g a u h p]
  push Not at v
  obtain ⟨α,rfl,f⟩ := v
  have y := early d g a h (w α rfl) f
  simp only [merged,Matrix.of_apply,cut,y,Option.getD_some]

end
end FastLDMI.Tier.Contact
