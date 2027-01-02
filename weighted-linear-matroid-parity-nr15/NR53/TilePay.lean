import NR53.TileCore

/-! The sampled masks, factors, and pivot lines are prepared and solved using the number of intervals as the operation count. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Contacts.Remap.Runs
open Finset Nested Postorder Postorder.Split PartialMove Elim
variable {F : Type} [Field F] [DecidableEq F]
  {x : Work F} {d : Table} {a b i j k m n o r t : ℕ}
  {ι : Type*} {δ σ : ℝ} {T : ι → ℝ}

theorem area_bill (w : Work F) (h : 2 ≤ σ) : area w ≤ bill σ w :=
  (WideChoice.cover (t:=w.span) w.pos_size h).trans
    (le_mul_of_one_le_left (WideChoice.nonneg ..)
      (by simp [Batch.layers] : (1:ℝ) ≤ Batch.layers w.input))

theorem pay_view_lines (P : ProductSpec F σ (fun n b => b ≤ n)) (h : 2 < σ) (w : ι → Work F) :
    Paid F w (fun i => (Grove.page (w i).input,lines (w i))) (fun i => bill σ (w i)) := by
  let z := Work.input ∘ w
  have a : Dense F σ (Batch.n ∘ z) (Batch.t ∘ z) :=
    ⟨P,h,fun _ => Work.pos_size _,fun _ => Work.long _⟩
  have k := Paid.input (F:=F) (a:=z) (T:=Batch.cost σ z)
  have r := PartialMove.result_cost (a:=fun i => (z i).2.2.1) (D:=fun i => (z i).2.1)
    a k.fst.fst k.fst.snd k.snd.fst k.snd.snd.fst
  have v := (Grove.pay_page a).pair (r.mono (fun i =>
    le_mul_of_one_le_left (zero_le_one.trans (a.limit i)) (by simp [Batch.layers])))
  exact ((pay_input w).mono (fun _ => area_bill _ h.le)).seq v

/-! One scattered write per row and axis pair suffices. All other entries on the physical rectangle remain zero. -/
section
variable {z : Feed F} {y : Mem (Grid F)}

def deposit (z : Feed F) (a : ℕ) (y : Mem (Grid F)) :=
  let t := z.1.1.1.width
  let i := a/t
  let j := a%t
  let p := pick z i j
  store y p.1 (store (y p.1) i (store (y p.1 i) j p.2))

def write (z : Feed F) := scan (fun _ _ _ => 0) (deposit z)
def scatter (z : Feed F) := write z (z.1.1.1.d*z.1.1.1.width)
def build (x : Work F) (d : Table) := scatter (loadPage x d)

theorem deposited (h : j < z.1.1.1.width) :
    deposit z a y k i j =
      if i*z.1.1.1.width+j = a ∧ k = (pick z i j).1 then (pick z i j).2 else y k i j := by
  let t := z.1.1.1.width
  have b : i*t+j = a ↔ i = a/t ∧ j = a%t := by
    constructor
    · rintro rfl
      rw [Nat.mul_comm i t,Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < t),
        Nat.div_eq_of_lt h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,zero_add]
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩;exact Nat.div_add_mod' _ _
  change _ = if i*t+j = a ∧ _ then _ else _
  simp only [b]
  by_cases p : i = a/t
  · subst i
    by_cases q : j = a%t
    · subst j
      by_cases u : k = (pick z (a/t) (a%t)).1 <;> dsimp [t] at u ⊢ <;> simp [deposit,store,u]
    · by_cases u : k = (pick z (a/t) (a%t)).1 <;> dsimp [t] at u q ⊢ <;> simp [deposit,store,u,q]
  · by_cases u : k = (pick z (a/t) (a%t)).1 <;> dsimp [t] at u p ⊢ <;> simp [deposit,store,u,p]

theorem written (h : j < z.1.1.1.width) :
    write z m k i j =
      if i*z.1.1.1.width+j < m ∧ k = (pick z i j).1 then (pick z i j).2 else 0 := by
  induction m with
  | zero => simp [write,scan]
  | succ m ih =>
    change deposit z m (write z m) k i j = _
    rw [deposited h,ih]
    split_ifs <;> first | rfl | omega

theorem Valid.correct (g : Valid x d) (h : i < x.d) (u : j < x.width) (o : ℕ) :
    build x d o i j = x.result o i j := by
  have z : i*x.width+j < x.d*x.width := calc
    _ < i*x.width+x.width := Nat.add_lt_add_left u _
    _ = (i+1)*x.width := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ h
  have q := g.at_pick h u
  have w : Batch.Ready x.input := Work.ready fun s b => by
    rw [g.pos _ (g.address b)]; exact (g.address b).trans_le x.wide
  let e := Equiv.refl (Fin x.width)
  have y := Work.listed (x:=x) (e:=e) (i:=⟨i,h.trans_le g.size⟩)
    (g.label _ (h.trans_le g.size)) ((h.trans_le g.size).trans_le x.wide)
  have v := Work.listed (x:=x) (e:=e) (i:=⟨j,u⟩) (g.label _ u) (u.trans_le x.wide)
  have c := (Work.ranks g.sound).read_at w (h.trans_le x.rows) (u.trans_le x.wide) y v q.1 o
  rw [build,scatter,written (z:=loadPage x d) u]
  have y₀ : i*(loadPage x d).1.1.1.width+j <
      (loadPage x d).1.1.1.d*(loadPage x d).1.1.1.width := z
  simp only [y₀,true_and,q.2]
  exact c.symm

end

end NR53.Contacts.Remap.Runs
