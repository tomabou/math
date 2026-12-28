import GMP.Common.Mix

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

def directVector (p : h.Loose) : SignalSpace n m :=
  atom (.inl (p.val,true))

noncomputable def standard : h.Group → Option (Node n m) → SignalSpace n m
  | .inr p,_ => h.directVector p
  | .inl _,q => h.newSymbol q

noncomputable def encoding : h.Group → Option (Node n m) → Bool → SignalSpace n m
  | .inl J,some x,true => h.projected J.val (h.active J.val x)
  | g,q,_ => h.standard g q

noncomputable def blend : h.Group → SignalSpace n m → Option (Node n m) → Bit
  | .inl _,C => h.newMass C
  | .inr _,_ => fun q => if q = none then 1 else 0

def genuine : h.Group → SignalSpace n m → Prop
  | .inl _,_ => True
  | .inr p,C => C = h.directVector p

theorem genuine_signal (g : h.Group) (q : Option (Node n m)) (b : Bool) :
    h.genuine g (h.encoding g q b) := by
  cases g
  · trivial
  · rfl

theorem standard_signal (g : h.Group) (q : Option (Node n m)) :
    h.encoding g q false = h.standard g q := by
  cases g <;> cases q <;> rfl

theorem spread_total (g : h.Group) (C : SignalSpace n m) : ∑ q, h.blend g C q = 1 := by
  cases g with
  | inl => exact h.normalized_new C
  | inr => simp [blend]

theorem spread_line {A : h.Plate} (a : h.Reduced A) (c : h.Terminal) (j : ℕ)
    (ok : h.genuine g C) : A c (h.outlet g j C) =
      ∑ q, h.blend g C q * A c (h.outlet g j (h.standard g q)) := by
  cases g with
  | inl => exact h.mix_new a c _ _ _
  | inr p =>
    obtain rfl : C = h.directVector p := ok
    simp [blend,standard]

theorem level_of_scan (sc : h.scanned J j x) :
    h.target J.val (h.active J.val x) = h.level x := by
  rw [target,inter_eq_left.mpr (h.active_sub (h.peak J) sc.1),
    h.active_size (h.peak J) sc.1,Nat.add_sub_of_le (h.range (h.peak J).1.1 sc.1).2.1]

theorem source_weight (sc : h.scanned J j x) :
    (h.visible J.val (h.active J.val x)).coeff x ≠ 0 := by
  rw [h.visible_iff]
  refine ⟨?_,h.untipped sc.2.1⟩
  rw [projected,h.level_of_scan sc,ite_eq_left rfl,h.diagonal (h.peak J) sc.1 sc.2.1]
  exact one_ne_zero

theorem support_listed (J : h.Peak) (nz : h.projected J.val Q x ≠ 0)
    (openAt : ¬t.Sealed x) : t.Listed x := by
  have mx := (mem_inter.mp (h.projection nz).2.1).1
  exact (h.facts.active x (h.frame.date.covered _ (h.frame.date.member (h.peak J).1.1) _ mx)).resolve_right openAt

theorem support_readable (J : h.Peak) (up : h.target J.val Q = h.base J.val+j)
    (nz : h.mass (h.projected J.val Q) (some x) ≠ 0) : h.scanned J j x := by
  obtain ⟨e,off⟩ := h.named_mass nz
  obtain ⟨lev,mem,_⟩ := h.projection e
  exact ⟨(mem_inter.mp mem).1,h.support_listed J e off,lev.trans up⟩

end GMP.Panels.FrozenChart
