import NR15.Tier.EhVisit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Book.Double
open Finset Substitute Substitute.Pool NR53.Recovery.Labels Mid Force
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {s : ℝ}
  {a : Argument F} {z : Region} {u : ℕ}

open Pins
namespace Roof
variable {i : J} {V : Type} [Fintype V] [DecidableEq V]
  {r : Visit F}


structure Work (a : Argument F) (z : Region) : Prop where
  works : Heavy.Size (input a)
  panel : Prefix z.a z.c z.d z.N (input a)
  bound : size a ≤ z.N
  maxDeck : (sheet a).1 ≤ size a+2
  mass : initial a = z.m
  labels : count a ≤ z.N
  active : branch a = true

theorem work {f : ℕ → Option z.H} (b : Budgeted a z f) : Work a z :=
  ⟨b.works,b.panel,b.quota.choose_spec.bound,b.quota.choose_spec.max,b.mass,b.labels,b.active⟩

theorem prepare (w : Directory F J) (s : ℝ) (u : J → ℕ)
    (r : ∀ i, Work (w.arg i) (w.zone i)) :
    Paid F w.raw (fun i => shortData (w.arg i)) (fun i => localTime s (w.zone i) (u i)) := by
  let z := w.zone
  let T := fun i => localTime s (z i) (u i)
  have p (i : J) : Prefix (z i).a (z i).c (z i).d (z i).N (heavy (w.arg i)) := by
    have b := (r i).panel
    exact ⟨b.heavy,b.tail,b.rows,b.cols⟩
  have d (i : J) : size (w.arg i) ≤ (z i).N := (r i).bound
  have f (i : J) : Heavy.Size (heavy (w.arg i)) := by
    have b := (r i).works
    exact ⟨b.pos,b.width,b.groups,b.purePairs,b.shared,b.firstRows⟩
  have t (i : J) : Space (w.arg i) (T i) :=
    slots s (u i) (p i) (d i) ((r i).maxDeck.trans (Nat.add_le_add_right (d i) 2))
  have q : Paid F w.raw w.arg T :=
    paid_arrive w.raw w.zone s u (fun i => route_cap s _ (r i).mass (r i).labels) d p
  have y := (paid_heavy w.arg t).seq
    ((NR15.Strip.paid (fun i => heavy (w.arg i)) f).mono (fun i => Mid.pass s _ (p i)))
  exact q.seq ((Paid.input.pair y).seq (paid_data w.arg t _))

theorem prepay (s : ℝ) (z : Region) (u : ℕ) :
    localTime s z u ≤ Upper.own s (4*z.m) (64*z.N) u := by
  have b := z.shape
  have v : lanes z.a z.c z.d z.N ≤ 4*z.m := by
    apply Nat.le_of_mul_le_mul_right _ (b.one.trans_le b.le)
    refine (at_ge b).trans ?_
    unfold areaAt
    nlinarith only [Nat.mul_le_mul b.rows b.rest, Nat.mul_le_mul_right z.N b.light]
  unfold localTime Upper.own Upper.amount Upper.area
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) _)
    ((by norm_num : (0:ℝ) ≤ 136).trans (Upper.factor_low s))

theorem slender {X Y : Pool F} {m N : ℕ} (v : Upper.Shape m (64*N) X Y)
    (k : m ≤ N) : Upper.Slender (4*m) (64*N) X Y := by
  obtain ⟨h,_,d,p,u,w⟩ := v
  exact ⟨by omega,by omega,d,by omega,by omega,by nlinarith [Nat.mul_le_mul u w],w⟩

def price (s : ℝ) (z : Region) (ℓ : ℕ) :=
  Upper.unitFee s * Upper.amount (s-1) (4*z.m) (64*z.N) ℓ +
    ((8*z.m:ℕ):ℝ)*((z.N:ℝ)+1) + balance s z

theorem allocation (e : 2 < s) {D : Deck} {f : ℕ → Option z.H}
    (u : D.n true + D.n false ≤ 8*z.m) (h : Book.Shares D z f) :
    Upper.unitFee s * Upper.amount (s-1) (4*z.m) (64*z.N) (D.n true) +
      ((∑ j : Fin (D.n true), Mid.price s z (f (D.atSlot true j.val))) +
        (∑ j : Fin (D.n false), Mid.price s z (f (D.atSlot false j.val)))) ≤
          price s z (D.n true) := by
  have g := Book.header_used D
  have p := z.pieces (f ∘ Book.atHeader D) (fun _ _ => h.parent _ _) (by
    intro i j a
    exact h.separate _ (g i).1 _ (g j).1 (fun t => a (Book.header_inj D t)) (g i).2 (g j).2)
    h.live
  let t := ((8*z.m:ℕ):ℝ)*((z.N:ℝ)+1)
  have v : -t + (∑ _i : Fin (D.n true) ⊕ Fin (D.n false), ((z.N:ℝ)+1)) ≤
      allot s z.M z.S z.Y z.x := by
    have b := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr u)
      (by positivity : 0 ≤ (z.N:ℝ)+1)
    rw [show (∑ _i : Fin (D.n true) ⊕ Fin (D.n false), ((z.N:ℝ)+1)) =
      ((D.n true+D.n false:ℕ):ℝ)*((z.N:ℝ)+1) by simp [mul_add]]
    apply le_trans _ (allot_nn e _ _ _ _)
    unfold t
    linarith only [b]
  have y := p.pay (fun i => allot_nn e z.M z.S z.Y i)
    (fee:=Mid.price s z ∘ f ∘ Book.atHeader D) (add:=fun _ => (z.N:ℝ)+1) (fun _ => le_rfl) v
  rw [Fintype.sum_sum_type] at y
  refine (add_le_add_right (neg_add_le_iff_le_add.mp y) _).trans ?_
  exact le_of_eq (add_assoc ..).symm

end Roof
end NR53.Recovery.Book.Double
