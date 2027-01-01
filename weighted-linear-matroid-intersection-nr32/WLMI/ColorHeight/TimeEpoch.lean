import WLMI.ColorHeight.TimeUndo

/-! # Net changes to price rows in an adaptive epoch

The selected parameters may vary with the input state. The bound uses
only the dimension and the enclosing block length.
-/
noncomputable section
namespace WLMI.ThreadBits.Digits.RealTime
open Model Panel Epoch
variable {K : Type} [Field K] [DecidableEq K] {n d l k τ h j r M χ b : ℕ}
set_option maxHeartbeats 250000
set_option maxRecDepth 4096

namespace Increases

theorem loop {X Y : Type} (a : X → Portal.Header n) (b : Y → Portal.Header n)
    (f : X → (X ⊕ Y) × ℕ) (hf : ∀ x, Increases r (a x) (Sum.elim a b (f x).1))
    (m : ℕ) (x : X) (y : Y) (he : (loopRun f m x).1 = some y) :
    Increases (m*r) (a x) (b y) := by
  induction m generalizing x with
  | zero => simp [loopRun] at he
  | succ m ih =>
    have hx := hf x
    rw [loopRun] at he
    simp only [addCost] at he
    rw [Nat.succ_mul,Nat.add_comm]
    split at he
    · rename_i u hu
      rw [hu] at hx
      exact hx.trans (ih u he)
    · rename_i u hu
      rw [hu] at hx
      cases Option.some.inj he
      exact hx.more (Nat.le_add_right _ _)

variable {J : Bands.Rack K n h} (E : Epoch.Engine J d k l b j M χ τ)

theorem route_header (an : Chase.Answer n) (v : Walk K n d k)
    (z : Ribbon.Index J.tree (d+k) l) :
    Sum.elim (fun z => z.1.1) Prod.fst (route J an v z) = v.1 := by
  unfold route
  split <;> rfl

theorem follow_header (L T : ℕ) (u : Raw J d k l) (v : Chase.Answer n) :
    Increases v.2.2.length u.2.1.1
      (Sum.elim (fun z => z.1.1) Prod.fst (follow E L T (u,v))) := by
  rw [follow,route_header]
  have hh := undo E.press E.hk T (parameters (J:=J) (d:=d) (k:=k) (l:=l) (u,v))
  exact ⟨hh.cost,hh.left,hh.right⟩

theorem path (L T : ℕ) (u : Raw J d k l) :
    Increases (WLMI.Flow.limit (Chase.size n) j) u.2.1.1
      (Sum.elim (fun z => z.1.1) Prod.fst ((step E L T).run u).1) := by
  rw [(step_le E (u:=u) (an:=((seek E L).run u).1) (T:=T) (L:=L) rfl).1]
  exact (follow_header E L T u _).more (seek_length E L u)

theorem read_rule {X Y Z : Type} (a : Y → Portal.Header n)
    (m : ℕ) (p : Cmd K (X × Y × Z) ((Y × Z) ⊕ Y))
    (hp : ∀ u, Increases r (a u.2.1) (Sum.elim (fun z => a z.1) a (p.run u).1))
    (u : X × Y × Z) :
    Increases (m*r) (a u.2.1) (a ((readBack m p).run u).1) := by
  unfold readBack
  rw [Cmd.run,rep_eq]
  simp only [addCost]
  split
  · exact refl _ _
  · rename_i v hv
    exact loop (fun z : Y × Z => a z.1) a
      (fun z => addCost 4 (p.run (u.1,z)))
      (fun z => hp (u.1,z)) m u.2 v hv

theorem read (T : ℕ) (u : Raw J d k l) :
    Increases (steps n * WLMI.Flow.limit (Chase.size n) j) u.2.1.1 ((run E T).run u).1.1 :=
  read_rule Prod.fst (steps n) (step E (bound n) T) (path E (bound n) T) u

theorem close_header (H : Press K l n d k τ) (u : Flag.Alphabet K l × Walk K n d k) :
    (close H u).1 = u.2.1 := by
  unfold close
  split <;> rfl

theorem join_value {A B X Y Z : Type} {f : A × B → X} {g : A × Y → Z} {c e : ℕ}
    (p : Build K f c) (r : Cmd K X Y) (q : Build K g e) (x : A × B) :
    ((Cmd.seq (.pair (.atom .fst) (.seq p.program r)) q.program).run x).1 =
      g (x.1,(r.run (f x)).1) := by
  simp only [Cmd.run,addCost,(p.spec _).1,(q.spec _).1]

theorem phase (T : ℕ) (u : Launch K n d l) :
    Increases (steps n * WLMI.Flow.limit (Chase.size n) j)
      u.2.2.1.1 ((Epoch.phase E T).run u).1.1 := by
  rw [Epoch.phase,join_value (startCode J E.hn E.hh) (run E T) (closeCode E.press),close_header]
  exact read E T (Epoch.start J E.hn k u)

def updates (n k : ℕ) := steps n * WLMI.Flow.limit (Chase.size n) (2*k)

theorem menu (W : Menu.Supply n d k h l χ) (T : ℕ) (u : Launch K n d l) :
    Increases (updates n k) u.2.2.1.1 ((Menu.program W T).run u).1.1 := by
  rw [Menu.program,(Menu.select _ _ u).1]
  let e := Menu.tableOf W (Menu.index u)
  have hj : e.j ≤ 2*k := by
    calc
      _ ≤ 2^e.j := (Nat.lt_two_pow_self).le
      _ ≤ e.M*2^e.j := Nat.le_mul_of_pos_left _ e.good.pos
      _ = _ := e.good.split
  apply (phase (e.engine (Twin.world K)) T u).more
  unfold updates WLMI.Flow.limit
  gcongr

end Increases

end WLMI.ThreadBits.Digits.RealTime
