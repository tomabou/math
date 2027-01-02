import NR53.ElimTree

/-! A uniform program for P.2 on inputs with height a power of two. -/
set_option autoImplicit false
namespace NR53.Elim.Instance
variable {F : Type} [Field F] [DecidableEq F] {s : ℝ}

abbrev Internal (F : Type) := {x : Instance F // 0 < x.d}

omit [Field F] [DecidableEq F] in
theorem time_budget (hs : 2 ≤ s) :
    Budget (fun x : Instance F => x.time s) :=
  wide_budget (fun x => x.pos) (fun x => x.fit) hs

theorem first_call (hs : 2 ≤ s) :
    Paid F (fun x : Internal F => x.val.arg)
      (fun x => x.val.left.arg) (fun x => x.val.time s) :=
  (fixed_halve.paid _ ((time_budget hs).pull (fun x : Internal F => x.val))).congr
    (fun x => x.val.halve_eq x.property)

theorem second_call (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 ≤ s) :
    Paid F (fun x : Internal F => (x.val.arg,x.val.left.val))
      (fun x => x.val.right.arg) (fun x => x.val.time s) := by
  have a := Paid.input (F := F) (a := fun x : Internal F => (x.val.arg,x.val.left.val))
    (T := fun x => x.val.time s)
  apply ((a.fst.seq (first_call hs)).pair a.snd).seq
  have h := paid_bottom P hs (fun x : Internal F => x.val.half) (fun x => x.val.w)
    (fun x => x.val.t) (fun x => x.val.X) (fun x => x.val.left.val)
    (fun x => x.val.hpos) (fun x => x.val.half_le.trans x.val.fit)
  exact h.mono (fun x => wide_mono x.val.half_le hs)

theorem last_call (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 ≤ s) :
    Paid F (fun x : Internal F => ((x.val.arg,x.val.left.val),x.val.right.val))
      (fun x => x.val.val) (fun x => x.val.time s) := by
  have a := Paid.input (F := F)
    (a := fun x : Internal F => ((x.val.arg,x.val.left.val),x.val.right.val))
    (T := fun x => x.val.time s)
  have prep := (((a.fst.fst.seq (first_call hs)).fst).pair a.fst.snd).pair a.snd
  apply prep.seq
  have h := paid_unite P hs (fun x : Internal F => x.val.half) (fun x => x.val.w)
    (fun x => x.val.t) (fun x => x.val.left.val) (fun x => x.val.right.val)
    (fun x => x.val.hpos) (fun x => (x.val.twice x.property).symm.le.trans x.val.fit)
  exact (h.mono (U := fun x => x.val.time s) (fun x => by
    rw [← x.val.twice x.property]; exact le_rfl)).congr
      (fun x => (x.val.at_node x.property).symm)

theorem compiled (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s) :
    Paid F (fun x : Instance F => (x.arg,x.d)) val (fun x => x.time s) := by
  have z : Fixed F (fun _ : Args F => ((fun _ => (0:ℕ)),Formula.zeroGrid F) :
      Args F → Table F) := (Fixed.num 0).empty.pair (Fixed.lit 0).empty.empty
  refine (tree F s).implement (ratio hs) (time_budget hs.le) z ?_ ?_ ?_
    (first_call hs.le) (second_call P hs.le) (last_call P hs.le)
  · intro x hx
    exact ⟨Nat.sub_add_cancel hx,Nat.sub_add_cancel hx⟩
  · exact fun x hx => x.split s hx
  · let I := {x : Instance F // x.d = 0}
    have h := paid_leaf (fun x : I => x.val.w) (fun x => x.val.t) (fun x => x.val.X)
      (fun x => x.val.pos.trans_le x.val.fit) (fun x => x.val.hw) hs.le
    have g := h.congr (f := fun x => x.val.val) (fun x => (x.val.at_zero x.property).symm)
    have src := Paid.input (F := F) (a := fun x : I => x.val.arg) (T := fun x => x.val.time s)
    have u := ((src.fst.fst.pair src.fst.snd).pair src.snd)
    apply u.seq
    have e : (fun x : I => x.val.n) = (fun _ => 1) := by
      funext x; simp [n,x.property]
    change Paid F (fun x : I => ((x.val.n,x.val.w,x.val.t),x.val.X))
      (fun x => x.val.val) (fun x => wideTime s x.val.n x.val.t)
    simp only [funext_iff.mp e]
    exact g

end NR53.Elim.Instance
