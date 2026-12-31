import Rank2.Machine

/-! A uniform high-level implementation. Each primitive occurrence has a
charge where it executes. Passing a value between procedures pays for a
result register, a return jump, an argument register and a call. A fixed
tuple of handles is passed by a single handle; construction of its fields
is charged separately. The monitoring fields of Run are ghost data. -/
set_option autoImplicit false
namespace Rank2.UniformDense
variable {α β : Type} {w w' b b' n k r : ℕ}

@[inline] def tick (c : ℕ) (t : Run α) : Run α := ⟨t.val,c+t.work,t.peak⟩

@[inline] def pass (u : Run α) (f : α → Run β) : Run β :=
  let v := f u.val
  ⟨v.val,u.work+4+v.work,max u.peak v.peak⟩

structure Post (u : Run α) (w b : ℕ) (P : α → Prop) : Prop where
  val : P u.val
  work : u.work ≤ w
  peak : u.peak ≤ b

variable {u v : Run α} {P Q : α → Prop} {S : β → Prop}

theorem Post.mono (h : Post u w b P) (hw : w ≤ w') (hb : b ≤ b') : Post u w' b' P :=
  ⟨h.val,h.work.trans hw,h.peak.trans hb⟩

theorem Post.imp (h : Post u w b P) (hp : ∀ x, P x → Q x) : Post u w b Q :=
  ⟨hp _ h.val,h.work,h.peak⟩

theorem Post.tick (h : Post u w b P) (c : ℕ) : Post (tick c u) (c+w) b P :=
  ⟨h.val,Nat.add_le_add_left h.work c,h.peak⟩

theorem Post.pass {f : α → Run β} (h : Post u w b P)
    (hf : ∀ a, P a → Post (f a) w' b' S) :
    Post (pass u f) (w+4+w') (max b b') S :=
  let v := hf _ h.val
  ⟨v.val,Nat.add_le_add (Nat.add_le_add_right h.work 4) v.work,max_le_max h.peak v.peak⟩

theorem Post.meets (h : Post u w b P) : Run.Meets u u.val w b :=
  ⟨rfl,h.work,h.peak⟩

/-- Changing the height monitor never affects the output or time. -/
structure Same (u v : Run α) : Prop where
  val : u.val = v.val
  work : u.work = v.work

theorem Same.tick (h : Same u v) (c : ℕ) : Same (tick c u) (tick c v) :=
  ⟨h.val,congrArg (c+·) h.work⟩

theorem Same.pass {f g : α → Run β} (h : Same u v) (hfg : ∀ a, Same (f a) (g a)) :
    Same (pass u f) (pass v g) := by
  unfold UniformDense.pass
  rw [h.val,h.work]
  exact ⟨(hfg _).val,congrArg (_+·) (hfg _).work⟩

theorem Same.refl (u : Run α) : Same u u := ⟨rfl,rfl⟩

end Rank2.UniformDense
