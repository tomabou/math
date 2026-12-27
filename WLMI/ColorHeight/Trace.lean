import WLMI.ColorHeight.Raw

/-! # Bridge to the paid observation of a typed program

One common denominator works for every real leaf, before and after each
executed instruction, and for the final output. The real inputs may be
embedded anywhere in the typed value. No condition is imposed on the size
or well-formedness of field or natural arithmetic.
-/
noncomputable section
namespace WLMI.ColorHeight
open History Twin BodyHeight WeightBits Model
variable {t k b D : ℕ} {x : V} {c : Twin.Tree}

theorem Safe.observe_run (h : Safe k c) (hk : k ≤ b) (hD : 0 < D)
    (hb : D ≤ 2^b) (hx : RealLeaves D b x) :
    RealRun (observe c x) (b + (observe c x).events.length*(k+2)) := by
  let s : WeightBits.State k := ⟨D,b,hD,hb,hk⟩
  have g : (real_policy k).Good s x := hx
  obtain ⟨u,hu,hr,ho⟩ := (preserve (c:=c) (real_static k _) g).collect (h x)
  have hs : u.bound ≤ b + (observe c x).events.length*(k+2) := Ext.growth hu
  exact ⟨u.den,u.pos,u.small.trans (Nat.pow_le_pow_right (by decide) hs),
    fun e h => ⟨RealLeaves.mono (hr e h).1 hs,RealLeaves.mono (hr e h).2 hs⟩,
    RealLeaves.mono ho hs⟩

/-- The common bound remains valid when the computation is interrupted
at a paid tick including during a rejected search. -/
theorem Safe.alarm (h : Safe k c) (fuel : ℕ) : Safe k (.alarm fuel c) := by
  intro x
  rw [observe]
  apply Checked.delay
  apply Checked.next
  · obtain ⟨l,hl⟩ := BodyHeight.watched (observe c x) fuel
    intro e he
    apply h x e
    rw [hl]
    exact List.mem_append_left _ he
  · intro; exact .done _

variable {X Y : Type} {f : X → Y} {p : Build ℚ f t} {I : Twin.Link X X} {J : Twin.Link Y Y}

theorem Safe.typed (h : Safe k (tree p.program))
    (hp : Twin.Program (base (@Eq ℚ)) I J p.program p.program)
    (z : X) (hk : k ≤ b) (hD : 0 < D) (hb : D ≤ 2^b)
    (hz : RealLeaves D b (I.repr z)) :
    RealRun (observe (tree p.program) (I.repr z)) (b + t*(k+2)) ∧
    out (tree p.program) (I.repr z) = J.repr (f z) := by
  have e := hp.erased z
  constructor
  · apply (h.observe_run hk hD hb hz).mono
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_right
    apply (Journal.length_le _).trans
    rw [erase_observe,e]
    exact (p.spec z).2
  · unfold out
    rw [erase_observe,e]
    exact congrArg (J.repr (K:=ℚ)) (p.spec z).1

theorem Safe.no_weight_inputs (h : Safe k (tree p.program))
    (hp : Twin.Program (base (@Eq ℚ)) I J p.program p.program)
    (z : X) (hz : RealLeaves 1 k (I.repr z)) :
    RealRun (observe (tree p.program) (I.repr z)) (k + t*(k+2)) :=
  (h.typed hp z le_rfl (by decide) (Nat.two_pow_pos _) hz).1

end WLMI.ColorHeight
