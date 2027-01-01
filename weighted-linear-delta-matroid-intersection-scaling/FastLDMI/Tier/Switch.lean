import FastLDMI.Tier.File

/-! # A virtual pivot updates the hub, offset and two prices -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor
noncomputable section
variable {V U W I K : Type} [Field K] [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  {C D : V → Prop} {e : U → V}
  {g : V → I} {L B : Matrix V V K} {A M : Polar.Change V K}

variable {P : Book V K} {x : Bed V K} {h i j : V}
  {k : U} {q r : V → ℤ} {f : V → K} {l : ℤ}
  {J : Finset U}

variable {p : V → ℤ} {v : V → K} {δ : ℤ} {N : Polar.Change V K} {t : Twig V K}

variable {P₀ : Book V K} {d : Disk V K} {Y : Bin V K} {j₀ : U}

variable {u : Store V K} {c : V → Twig V K}


open Polar.Frontier
variable {D₀ : Disk V K} {a b : U} {Z : Bin V K} {P₁ : Book V K}


def Disk.switch (d : Disk V K) (h i : V) : Disk V K :=
  {d with base := flipPrice d.base (pattern i h)}

def Switch (C : V → Prop) (h i : V) (M A : Polar.Change V K) :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span C e →
    ∀ j k, e j = h → e k = i → block e A = turn K (pattern k j) * block e M

def openedFee (q : V → ℤ) (h i j : V) := if j ∈ pattern i h then q j else 0

structure Update (C : V → Prop) (h i : V) (P P₁ : Book V K) (q r : V → ℤ) : Prop where
  center : C i
  same : ∀ j, C j → P₁.mate j = P.mate j
  payment : ∀ j, C j → P₁.pay j = P.pay j
  hidden : ∀ j, C j → ¬P₁.visible j
  offset : ∀ j, C j → P₁.offset j = P.offset j + openedFee q h i j
  price : ∀ j, C j → r j = flipPrice q (pattern i h) j

omit [Fintype V] [Fintype U] [Field K] in
theorem sub_pattern (s : Span C e) (n : e a = h) (u : e k = i) :
    e b ∈ pattern i h ↔ b ∈ pattern k a := by
  simp [pattern,mem_symmDiff,← n,← u,s.inj.eq_iff]

omit [Fintype V] [Fintype U] [Field K] in
theorem flip_sub (s : Span C e) (n : e a = h) (u : e k = i) :
    flipPrice q (pattern i h) ∘ e = flipPrice (q ∘ e) (pattern k a) := by
  ext j
  simp [flipPrice,sub_pattern s n u]

omit [Fintype V] [Fintype U] [Field K] in
theorem shift_flip (m : Shift C h p q l)
    (d : ∀ j, C j → r j = flipPrice q (pattern i h) j) :
    Shift C i (flipPrice p (pattern i h)) r l := by
  intro j v
  rw [d _ v,flipPrice,flipPrice,m _ v]
  simp only [pattern,mem_symmDiff,mem_singleton]
  split_ifs <;> grind

omit [Fintype V] [Field K] in
theorem Update.bill (m : Update C h i P P₁ q r) (s : Span C e) (n : e a = h) (u : e k = i) :
    ∑ b, P₁.offset (e b) = (∑ b, P.offset (e b)) + cost (q ∘ e) (pattern k a) := by
  have c : ∀ b, P₁.offset (e b) = P.offset (e b) +
      if b ∈ pattern k a then q (e b) else 0 := by
    intro b
    simp only [m.offset _ (s.mem b),openedFee,sub_pattern s n u]
  rw [sum_congr rfl (fun b _ => c b),sum_add_distrib,← sum_filter]
  simp [cost]

omit [Fintype U] in
theorem switch_price (p : U → ℤ) (k a : U) :
    flipPrice (flipPrice p {a}) (pattern k a) = flipPrice p {k} := by
  ext i
  simp only [flipPrice,pattern,mem_symmDiff,mem_singleton]
  split_ifs <;> grind

variable {O : Polar.Change V K}


namespace File
variable (w : File P P₀ Y C h q M l d A N)
include w

omit [Fintype V] in
theorem switch (v : Update C h i P P₁ q r) (m : Switch C h i M O) :
    File P₁ P₀ Y C i r O l (d.switch h i) A N := by
  have mate := fun j p => (v.same _ p).trans (w.linked.mate j p)
  have pay := fun j p => (v.payment _ p).trans (w.linked.payment j p)
  refine ⟨w.old,w.children,⟨w.linked.start,mate,pay,v.hidden,w.linked.sparse,?_,?_⟩,
    v.center,w.positive,shift_flip w.price v.price⟩
  · intro U _ _ e s j k t u
    obtain ⟨b,y⟩ := s.fill _ w.center
    exact (w.linked.valid s j b t y).choose k
  intro U _ _ e s j k t u
  obtain ⟨b,y⟩ := s.fill _ w.center
  apply (installed_iff s u j mate pay).mpr
  let p := d.pack e j b
  have x : (d.switch h i).pack e j k = p.choose k := rfl
  rw [x]
  refine ⟨?_,?_,?_⟩
  · rw [v.bill s y u,w.linked.sum s t y,p.choose_offset k _ l]
    have z : grow (p.target (d.low.q ∘ e)) p.hub l = q ∘ e := by
      rw [show p.target _ = _ from (w.linked.base s t y).symm]
      exact (w.price.view s y).symm
    change _ = _ + (p.offset (d.low.q ∘ e) +
      cost (grow (p.target (d.low.q ∘ e)) p.hub l) (pattern k p.hub))
    rw [z,add_assoc]; rfl
  · change flipPrice d.base (pattern i h) ∘ e =
      flipPrice (flipPrice (d.low.q ∘ e) {j}) {k}
    rw [flip_sub s y u,Installed.flip w.linked s t y,switch_price]
  rw [p.choose_change,m s b k y u,Installed.effect w.linked s t y,Matrix.mul_assoc]
  rfl

end File

end
end FastLDMI.Tier
