import WLMI.PivotBits.TraceMove
import WLMI.PivotBits.TraceTyped

/-! # Instruction charges throughout the deterministic predecessor walk -/
noncomputable section
namespace WLMI.PivotBits.TraceCheck
open WLMI.Twin WLMI.History WLMI.BodyHeight WLMI.Model WLMI.Height
variable {k r n b : ℕ} {x : V} {a c h : Twin.Tree}
variable {D F : Tab ℚ r n}

theorem via {X Y : Type} (q : X → V) (w : Y → V) (f : X → X ⊕ Y)
    (P : X → Prop) (J : X → V) (u : X) (hu : P u)
    (hp : ∀ x y, P x → f x = .inl y → P y)
    (ha : plain a = true) (hi : out a x = q u)
    (hh : plain h = true) (hj : ∀ y, out h (.prod x (q y)) = J y)
    (hb : ∀ y, P y → OK k c (J y))
    (hs : ∀ y, (out c (J y)).out = (f y).map q w) :
    OK k (.repeatUntil n a (.seq h c)) x := by
  apply typed q w f P hu hp (free ha) hi
  · intro y hy
    apply seq (free hh)
    rw [hj]
    exact hb y hy
  · intro y
    rw [out_seq,hj]
    exact hs y

theorem encoded (hd : Table rational (Matrix.of D) b) :
    Cells b ((tableOf r n).repr D) := by
  intro i j
  have he : (tableOf r n).repr (K:=ℚ) D =
      .array (fun i => .array fun j => .field (D i j)) :=
    congrArg Value.array (funext fun i => congrArg Value.array
      (funext fun j => includeScalar_self (D i j)))
  rw [he,Value.read]
  split
  · rw [Value.read]
    split
    · exact magnitude_le.mpr (((joint_cells _).mpr hd).reduced ⟨_,_,rfl⟩)
    · change magnitude 0 ≤ _
      rw [magnitude_le]
      simp [WeightBits.Height]; exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  · change magnitude 0 ≤ _
    rw [magnitude_le]
    simp [WeightBits.Height]; exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))

theorem both {S : Pair ℚ r n} (h : Solver.From D F S)
    (hd : Table rational (Matrix.of D) b) (hf : Table rational (Matrix.of F) b) :
    Both (budget rational r b) ((tables r n).repr S) :=
  ⟨encoded (h.height hd hf).1,encoded (h.height hd hf).2⟩

abbrev augIn (r n : ℕ) := Twin.pair (weight n) (current r n)
abbrev moveIn (r n : ℕ) := Twin.pair (edges r n) (node r n)
abbrev walkIn (r n : ℕ) := Twin.pair (augIn r n) (path r n)

theorem motion (z : Build.MoveIn ℚ r n) :
    (out (tree (Build.moveCode (K:=ℚ) (r:=r) (n:=n)).program) ((moveIn r n).repr z)).out =
      (WLMI.move z.1 z.2).map (node r n).repr (tables r n).repr := by
  have he := repr (p:=Build.moveCode (K:=ℚ) (r:=r) (n:=n))
    (Twin.Proofs.WLMI.Model.Build.moveCode (base (@Eq ℚ))) z
  exact (congrArg Value.out he).trans (asSum _)

theorem walk (z : Build.AugIn ℚ r n) (pl : WLMI.Plan r n) (hz : Solver.From D F z.2.1)
    (hd : Table rational (Matrix.of D) b) (hf : Table rational (Matrix.of F) b) :
    OK (budget rational r b) (tree (Build.walkCode (K:=ℚ) (r:=r) (n:=n)).program)
       ((walkIn r n).repr (z,pl)) := by
  apply opt
  · apply via (node r n).repr (tables r n).repr (WLMI.move pl.2.1)
      (fun u => Solver.From D F u.1) (fun u => (moveIn r n).repr (pl.2.1,u)) (z.2.1,pl.1) hz
    · intro u v hu he
      have hw := hu.move pl.2.1 u.2
      rw [show WLMI.move pl.2.1 (u.1,u.2) = _ from he] at hw
      exact hw
    · rfl
    · simplifyOut
      rfl
    · rfl
    · intro u
      simplifyOut
      rfl
    · intro u hu
      exact move r n (both hu hd hf)
    · intro u
      exact motion (pl.2.1,u)
  · exact free rfl
  · intro y _
    exact free rfl

end WLMI.PivotBits.TraceCheck
