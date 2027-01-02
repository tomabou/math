import NR53.InitLabPeriodReverseWork
import NR53.InitLabPeriodReaderBudget
import NR53.InitLabPeriodReverseInvoice
import NR53.WideLabLedgerLogCost
import NR53.WideLabLedgerWave
import NR53.InitLabPeriodDualReentry
import NR53.InitLabPeriodRegisterPrice

/-! The linear pieces of dispatch and the full prefix scan are dominated by the rectangular charge for the same reversal. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
namespace Reversal
variable {a : Reversal F} {x : I → Reversal F}

theorem read_limit (p : 1 ≤ u) (v : 1 ≤ N) (r₀ : rank ≤ u^12)
    (depth : 4*(H+2)+5+d ≤ 10000*u^4) :
    readBudget N rank (H+2) d ≤ 100000 * base u N := by
  have h := Nat.pow_le_pow_right p (by decide : 4 ≤ 12)
  have b : (rank:ℝ) + ((H+2:ℕ):ℝ) + d + 1 ≤ 10001 * (u:ℝ)^12 := by
    exact_mod_cast (show rank + (H+2) + d + 1 ≤ 10001*u^12 by omega)
  have y : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr v
  have w : 1 ≤ (logFactor (200*N):ℝ) := Nat.one_le_cast.mpr (logFactor_pos _)
  calc
    _ ≤ 2*(N:ℝ)*(10001*(u:ℝ)^12)*(2*(logFactor (200*N):ℝ))^2 := by
      unfold readBudget
      gcongr <;> linarith
    _ = 80008 * base u N := by unfold base;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by unfold base;positivity)

theorem linear_limit (a : Reversal F)
    (pair : a.pairs+a.width ≤ N) (row : a.rows ≤ N) (v : 1 ≤ N) :
    Restart.linear a.labels ≤ 4*(N:ℝ) := by
  have x : (a.pairs:ℝ) + a.width ≤ N := by exact_mod_cast pair
  change (a.width:ℝ) + a.pairs + a.rows + 1 ≤ _
  linarith only [x,Nat.cast_le (α:=ℝ) |>.mpr row,Nat.one_le_cast (α:=ℝ) |>.mpr v]

end Reversal
end Bound
end

/-! The forward program runs once. The answer and ledger pointers are passed on together with the stack data and next period length. -/
section
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
namespace Reversal
variable {a : Reversal F} {x : I → Reversal F}

def carry (a : Reversal F) :=
  (a.forward,a.kit.render,a.log,(a.answer,a.live),a.pairs,a.limit,a.scale^2)

theorem paid_carry (x : I → Reversal F) (h : Budget T)
    (w : ∀ i, ((x i).rows:ℝ) ≤ T i)
    (f : Paid F (input ∘ x) (forward ∘ x) T) :
    Paid F (input ∘ x) (carry ∘ x) T := by
  have u := Paid.input (F:=F) (T:=T) (a:=input ∘ x)
  have k := u.fst.fst.fst.fst
  have g := (k.snd.snd.pair k.snd.snd).thenFixed (Fixed.var.fst.times Fixed.var.snd) h
  have v := (u.fst.fst.snd.fst.pair (paid_live x h w))
  have p := k.fst.snd.pair (u.snd.snd.snd.pair
    (g.congr (f:=fun i => (x i).scale^2) (fun i => (pow_two _).symm)))
  exact f.pair (u.snd.fst.pair (u.snd.snd.fst.pair (v.pair p)))

theorem paid_next (x : I → Reversal F) :
    Paid F (carry ∘ x) (next ∘ x) T := by
  have u := Paid.input (F:=F) (T:=T) (a:=carry ∘ x)
  have k := u.snd.snd.snd.snd
  have p := (k.fst.pair k.snd.fst).pair (k.snd.snd.pair u.snd.fst.fst.fst.fst)
  exact u.fst.snd.fst.pair (p.pair u.fst.snd.snd)

/-! An address update and the next answer's correction board are the two inputs to a single charged ledger update. -/
structure Journal (a : Reversal F) (t : ℝ) : Prop where
  route : (a.log.route.1:ℝ) ≤ t
  width : (a.addresses.1.1:ℝ) ≤ t
  work : a.book.work ≤ t

theorem paid_book (x : I → Reversal F) (h : Budget T)
    (p : ∀ i, Journal (x i) (T i)) :
    Paid F (carry ∘ x) (fun i => (x i).book.run) T := by
  have k := Paid.input (F:=F) (T:=T) (a:=carry ∘ x)
  have w := (k.snd.snd.fst.pair k.fst.fst.snd).pair k.fst.fst.fst.snd
  exact w.seq (Ledger.paid_run (book ∘ x) h (fun i => (p i).route)
    (fun i => (p i).width) (fun i => (p i).work))

end Reversal
end Bound
end

/-! The finite disjoint cuts and the composed address map bound one log update by the same area even on the final reversal of a period. -/
section
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
namespace Reversal
variable {a : Reversal F} {x : I → Reversal F}

theorem journal_limit {k : ℕ} (p : 1 ≤ u) (w : 1 ≤ N)
    (n₀ : n ≤ N) (r : k ≤ 64*u^12) :
    Ledger.allowance n k ≤ 100000 * base u N := by
  have d : 1 ≤ (u:ℝ)^12 := one_le_pow₀ (Nat.one_le_cast.mpr p)
  have y : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr w
  have a : (k:ℝ) ≤ 64*(u:ℝ)^12 := by exact_mod_cast r
  have g : (n:ℝ) ≤ N := Nat.cast_le.mpr n₀
  calc
    _ ≤ 3*(N:ℝ)*(129*(u:ℝ)^12) := by
      unfold Ledger.allowance
      gcongr <;> linarith
    _ = 387*((u:ℝ)^12*N) := by ring
    _ ≤ 100000*base u N := mul_le_mul (by norm_num)
      (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _)))) (by positivity) (by norm_num)

theorem record {V : Type} [Fintype V] {B : Ledger.Base V n} {D : V → Ledger.Act F n}
    {k : ℕ} {e : Fin a.cargo.launch.width ↪ Fin n}
    {g : Fin a.addresses.1.1 ↪ Fin a.cargo.launch.width}
    {σ : Fin a.cargo.launch.width → Bool}
    (v : Ledger.Stored a.log e B D k) (z : Assign a.addresses g σ)
    (p : 1 ≤ a.scale) (w : 1 ≤ N) (n₀ : n ≤ N) (r : k ≤ 64*a.scale^12) :
    Journal a (100000 * base a.scale N) := by
  obtain ⟨x,y,h⟩ := Ledger.wave_charges (x:=a.cargo.launch) v z
  have t := journal_limit p w n₀ r
  exact ⟨x.trans t,y.trans t,h.trans t⟩

end Reversal
end Bound
end

/-! If no singleton survives, the branch returns the previous kit without reading any new stack. In both branches the new log and forward output remain available for closing the period. -/
section
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
namespace Reversal
variable {a : Reversal F} {x : I → Reversal F}

def resumed (a : Reversal F) :=
  if 0 < a.live then a.next.readyKit.render else a.kit.render

structure Resume (a : Reversal F) (t : ℝ) (q : ℕ) : Prop where
  contents : a.next.Unpacked
  price : a.next.price ≤ t
  delay : a.next.delay ≤ q

theorem paced_resume (x : I → Reversal F) (h : Budget T)
    (v : ∀ i, 0 < (x i).live → Resume (x i) (T i) (Q i)) :
    Paced F (carry ∘ x) (resumed ∘ x) T Q := by
  have y := Paced.input (F:=F) (T:=T) (Q:=Q) (a:=carry ∘ x)
  have m := y.snd.snd.snd.fst.snd.thenFixed ((Fixed.num 0).lt Fixed.var) h
  let j : {i // decide (0 < (x i).live) = true} → I := Subtype.val
  have l (i : {i // decide (0 < (x i).live) = true}) := v (j i) (of_decide_eq_true i.property)
  have t := (paid_next (T:=T ∘ j) (x ∘ j)).paced (Q ∘ j)
  have g := (Reentry.emit (next ∘ x ∘ j) (fun i => (l i).contents)).mono
    (U:=T ∘ j) (fun i => (l i).price)
  have p := t.seq (g.cap (fun i => (l i).delay))
  have s := Paced.choose (b:=fun i => (x i).next.readyKit.render)
    (d:=fun i => (x i).kit.render) h m p (y.snd.fst.pull Subtype.val)
  exact s.congr (fun i => if_congr (show decide (0 < (x i).live) = true ↔ 0 < (x i).live from decide_eq_true_iff) rfl rfl)

/-! A single uniform program. Both outcomes use the same forward result, and the only branch controlling reconstruction is the charged singleton count. -/
section
variable {r₀ h₀ N₀ : I → ℕ}

theorem paced_result (x : I → Reversal F) (e : 0 < δ) (u : δ ≤ 1/2)
    (g : ∀ i, Invoice (x i) δ (T i) (r₀ i) (h₀ i) (N₀ i))
    (p : ∀ i, Journal (x i) (T i))
    (v : ∀ i, 0 < (x i).live → Resume (x i) (T i) (Q i)) :
    Paced F (input ∘ x) (result ∘ x) T Q := by
  have h : Budget T := fun i => (g i).room
  have a := (paid_carry x h (fun i => (g i).scan) (paid_forward x e u g)).paced Q
  have w := Paid.input (F:=F) (T:=T) (a:=carry ∘ x)
  have d := w.snd.snd.snd.fst
  have c := (paid_book x h p).pair
    (w.fst.fst.snd.pair (d.fst.pair (d.snd.pair w.fst)))
  exact a.seq ((paced_resume x h v).pair (c.paced Q))

end

end Reversal
end Bound
end

/-! The reversal requires only physical consistency, scalar bounds and a size certificate for the new kit when a singleton remains. -/
section
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
namespace Reversal
variable {a : Reversal F} {x : I → Reversal F}

section

structure Valid (a : Reversal F) (rank H N : ℕ) : Prop where
  sound : a.cargo.Sound rank H a.limit N
  rank_le : rank ≤ a.scale^12
  cap : a.scale^12 ≤ N
  depth : 4*(H+2)+5+a.limit ≤ 10000*a.scale^4
  fits : Wave.FitsAt a.cargo.launch a.addresses
  tags : a.pairs + a.width ≤ N
  rows : a.rows ≤ N
  log : Journal a (100000 * base a.scale N)
  kit : 0 < a.live → a.next.Unpacked ∧ a.next.Size a.scale N (200*N)

namespace Valid
variable (g : Valid a rank H N)
include g

theorem positive : 1 ≤ a.scale := by
  have h : 0 < a.scale^12 := g.sound.smooth.dimension.trans_le g.rank_le
  by_contra! e
  rw [show a.scale = 0 by omega] at h
  norm_num at h

theorem wide : 1 ≤ N := g.sound.smooth.dimension.trans_le g.sound.smooth.maximum

theorem service : Service a rank H N :=
  ⟨g.sound,g.rank_le,g.cap,g.depth,g.fits,linear_limit _ g.tags g.rows g.wide⟩

theorem invoice (δ : ℝ) :
    Invoice a δ (allocation δ a.scale rank N a.cargo.short) rank H N := by
  have h := allocation_width δ rank N a.cargo.short g.positive
  refine ⟨g.service,(Nat.one_le_cast.mpr g.wide).trans h,(Nat.cast_le.mpr g.tags).trans h,
    (Nat.cast_le.mpr g.rows).trans h,
    (read_limit g.positive g.wide g.rank_le g.depth).trans (allocation_base ..),?_,?_⟩
  · intro z
    apply le_trans _ (allocation_scale ..)
    exact le_max_of_le_right (by simp only [z,ite_true,le_refl])
  intro z
  apply le_trans _ (allocation_scale ..)
  exact le_max_of_le_right (by simp only [z,Bool.false_eq_true,ite_false,le_refl])

theorem journal (δ : ℝ) : Journal a (allocation δ a.scale rank N a.cargo.short) :=
  ⟨g.log.route.trans (allocation_base ..),g.log.width.trans (allocation_base ..),
    g.log.work.trans (allocation_base ..)⟩

end Valid

end

/-! Charge the saved sparse stack directory by its actual size and absorb its depth constant into the uniform simulation reserve. -/
section

theorem Valid.resume (g : Valid a rank H N) (δ : ℝ) (w : 0 < a.live) :
    Resume a (allocation δ a.scale rank N a.cargo.short) (16*logFactor (200*N)) := by
  obtain ⟨h,z⟩ := g.kit w
  refine ⟨h,?_,z.delay_bound⟩
  calc
    _ ≤ 499*(a.scale:ℝ)^12*(↑(200*N:ℕ):ℝ)*(logFactor (200*N):ℝ)^2 := z.price_bound
    _ = 99800 * base a.scale N := by
      unfold base
      rw [Nat.cast_mul]
      norm_num
      ring
    _ ≤ 100000 * base a.scale N :=
      mul_le_mul_of_nonneg_right (by norm_num) (by unfold base;positivity)
    _ ≤ _ := allocation_base ..

theorem reserve {X Y : Type} {a : I → X} {b : I → Y} {L : ℕ}
    (h : Paced F a b T (fun i => L*Q i)) : Paced F a b T Q := by
  obtain ⟨p,C,D,t⟩ := h
  refine ⟨p,C,D*L,fun i q K e f => t i q K e ?_⟩
  rwa [← mul_assoc]

variable {r₀ h₀ N₀ : I → ℕ}

theorem program (x : I → Reversal F) (e : 0 < δ) (u : δ ≤ 1/2)
    (g : ∀ i, Valid (x i) (r₀ i) (h₀ i) (N₀ i)) :
    Paced F (input ∘ x) (result ∘ x)
      (fun i => cost δ (x i).scale (r₀ i) (N₀ i) (x i).cargo.short)
      (fun i => logFactor (200*N₀ i)) := by
  have k := paced_result x e u (fun i => (g i).invoice δ)
    (fun i => (g i).journal δ) (fun i => (g i).resume δ)
  refine reserve (L:=16) (k.grow 100000 ?_)
  intro i
  norm_num [allocation]

end

end Reversal
end Bound
end

end NR53.Branched.Rescan.Period
