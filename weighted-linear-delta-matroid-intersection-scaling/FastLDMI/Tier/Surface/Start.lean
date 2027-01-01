import FastLDMI.Tier.Surface.Loops

/-! # Read the physical pivot block and initialize a blank contact journal -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Surface
open Contact Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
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


def raw (v : Visible.Inputs K m k) := do
  let G ← ref v.grid
  let P ← Trial.upperLeft G
  Reform.negative P

def start (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (v : Visible.Inputs K m k) := do
  let A ← raw v
  let Y ← down t r e D F A
  let L ← ref v.leaf
  let R ← Visible.subtract Y L
  let J ← init K m
  Pulse.join R J

def pair (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k)
    (v : Visible.Inputs K m k) : Contact.State K m :=
  (Pass.down (backward t e D F) k le_rfl (Contact.core v.grid) + -v.leaf, Contact.empty K m)

omit [Fintype V] [DecidableEq V] in
theorem raw_val (v : Visible.Inputs K m k) : (raw v).val = Contact.core v.grid := rfl

omit [Fintype V] [DecidableEq V] in
theorem raw_time (v : Visible.Inputs K m k) : (raw v).time ≤ 40*(m+1)^2 := by
  have u := Trial.upperLeft_time (m:=m) (n:=k+k) v.grid
  have p := Reform.negative_time (Trial.upperLeft (m:=m) (n:=k+k) v.grid).val
  simp only [raw,bind_time,ref_val,ref_time]
  nlinarith

theorem start_spec (d : Regular t F) (c : Visible.Correct z r e D R X v) :
    (start t r e D F v).val = pair t e D F v ∧ alternating (pair t e D F v) ∧
      (start t r e D F v).time ≤ 112*(m+1)^2 + fee t m k := by
  have h : Alt (Contact.core v.grid) := alt_neg (core_alt (Pending.decode_alt c.alt))
  obtain ⟨u,a,w⟩ := down_spec d r e D h
  have l : Alt (-v.leaf) := by rw [c.leaves,neg_neg]; exact z.stored_alt e
  have b := Visible.subtract_time (down t r e D F (Contact.core v.grid)).val v.leaf
  have q := raw_time v
  have y := init_time K m
  simp only [start,bind_time,bind_val,ref_time,ref_val,raw_val,Pulse.join,init_val,
    Visible.subtract_val]
  refine ⟨by rw [u,sub_eq_add_neg]; rfl,alt_sum a l,?_⟩
  nlinarith

end
end FastLDMI.Tier.Surface
