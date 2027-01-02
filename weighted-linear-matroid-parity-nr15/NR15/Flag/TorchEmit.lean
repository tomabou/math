import NR15.Flag.MixUid
/-! Sparse transfers to numeric UID slots or to the original
physical coordinates, with arbitrary fixed pointwise operations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Torch
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {X Y : Type} {u : ι → X} {A : Ids} {D : Finset (Fin N)} {i₀ : Fin N}
    {dest : Mem ℕ} {g b : Mem Y}

def emit (A : Ids) (dest : Mem ℕ) (g b : Mem Y) :=
  scatter A.1 (dest ∘ A.2) (g ∘ A.2) b

theorem emit_on (a : Fold.Names A D) (u : Function.Injective (fun i : Fin N => dest i.val))
    (m : i₀ ∈ D) : emit A dest g b (dest i₀.val) = g i₀.val := by
  obtain ⟨k,l,v⟩ := a.exists (mem_image.mpr ⟨i₀,m,rfl⟩)
  have w : emit A dest g b ((dest ∘ A.2) k) = (g ∘ A.2) k := by
    refine scatter_on l ?_
    intro j h e
    obtain ⟨i,q,d⟩ := mem_image.mp (a.get h)
    simp only [Function.comp_apply,v,← d] at e ⊢
    rw [u e]
  simpa only [Function.comp_apply,v] using w

theorem emit_off (a : Fold.Names A D) (u : Function.Injective (fun i : Fin N => dest i.val))
    (m : i₀ ∉ D) : emit A dest g b (dest i₀.val) = b (dest i₀.val) := by
  refine scatter_off ?_
  intro j h e
  obtain ⟨i,q,d⟩ := mem_image.mp (a.get h)
  simp only [Function.comp_apply,← d] at e
  exact m ((u e).symm ▸ q)

theorem pay_emit {f : X → Ids} {a₀ : X → Mem ℕ} {w : X → Mem Y} {l : X → Mem Y}
    (q : Fixed F f) (h : Fixed F (fun x : X × ℕ => a₀ x.1 x.2))
    (s : Fixed F (fun x : X × ℕ => w x.1 x.2)) (e : Fixed F l)
    (b : Budget T) (v : ∀ i, ((f (u i)).1:ℝ) ≤ T i) :
    Paid F u (fun i => emit (f (u i)) (a₀ (u i)) (w (u i)) (l (u i))) T := by
  have r : Fixed F (fun x : X × ℕ => (x.1,(f x.1).2 x.2)) :=
    Fixed.var.fst.pair ((Fixed.var.fst.seq q.snd).get Fixed.var.snd)
  exact pay_scatter q.fst (r.seq h) (r.seq s) e b v

def bit (A : Ids) := emit A id (fun _ => true) (fun _ => false)
theorem present (a : Fold.Names A D) : bit A i₀.val = true ↔ i₀ ∈ D := by
  have u : Function.Injective (fun i : Fin N => id i.val) := Fin.val_injective
  by_cases h : i₀ ∈ D
  · exact iff_of_true (emit_on a u h) h
  have z : bit A i₀.val = false := emit_off a u h
  simp [z,h]

theorem paid_bit {q : ι → Ids} (b : Budget T) (v : ∀ i, ((q i).1:ℝ) ≤ T i) :
    Paid F q (bit ∘ q) T :=
  pay_emit (a₀:=fun _ => id) (w:=fun _ _ => true) Fixed.var Fixed.var.snd
    (by circuit) (show Fixed F (fun _ : Ids => fun _ : ℕ => false) by circuit) b v

end NR15.Flag.Aux.Torch
