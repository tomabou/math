import NR53.SpliceNameMap

/-! A whole unchanged interval leaves the exception array unchanged, even if past entries were explicit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}
variable {a : Film F}
variable {c : Device F} {s' : Pocket F} {z' : Carried F}
open EchoCheck Skew.Hubs.Delayed
variable {q : Reel F} {π : Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Classical
variable {ρ' : Fin n → ℕ} {A : Posted F (Fin n)} {l : ℕ}
variable {u v₀ : Delayed.Desk F w.peel.Tops (Fin n)}
  {Z₀ : Fin n → Finset w.peel.Free} {i₁ : Fin n} {b : ℕ}
variable {β : ℕ} {s₁ : Reserve.Station F} {Q : Reserve.Index} {j₁ : Fin n}
open Matrix Wedge.Ladder
variable {L : Set (Fin n)} {V : w.afterHubs.Resolution} {N : ℕ}
  {f : Cursor F} {Y : Mem Bool}
open Skew.Hubs.EndTime
variable {old pins names : Mem ℕ} {k₁ : Fin n}
variable {B T : ℕ} {p₀ p₁ : Mem ℕ} {u₀ u₁ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {i₂ : Fin n} {v₁ v₂ : Delayed.Desk F w.peel.Tops (Fin n)}
  {k₂ r₂ t₂ : ℕ}
open OrderTree
variable {J α ω : ℕ} {S T₁ : Finset ℕ} {G G' : OrderTree.Log.Book} {σ : Fin n → Bool}
variable {C : Mem (ℕ × F)} {a₀ : Front.Data F} {m₀ : Stick F}
open Reserve.Splice
variable {extras : Mem ℕ} {M : Table F w.peel.Tops (Fin n)}

theorem label_cross (f : Function.Injective ρ) (h : w.Labeled ρ N u names extras)
    (d : w.Passed ρ old pins N u names B v₀ p₀) :
    w.Labeled ρ B v₀ p₀ extras := by
  refine ⟨?_,?_,fun i a l => h.vacant _ a ((w.span_le d).trans l)⟩
  · have g : p₀ 1 = names 1 := by
      clear h
      induction d with
      | init => rfl
      | gap _ _ ih => exact ih
      | one _ _ _ _ _ _ ih => exact (store_other _ _ (by omega)).trans ih
    exact g.trans h.source
  intro i a l
  obtain ⟨b,_,q,t⟩ := w.span_values f d i
  by_cases z : N ≤ ρ i
  · have r : i ∈ w.Stretch ρ N B := mem_filter.mpr ⟨mem_univ _,a,z,l⟩
    rw [ite_eq_left (h.vacant _ a z),q,t,ite_eq_left r,b]
    exact ⟨.inl r,(ite_eq_left r).symm⟩
  have r : i ∉ w.Stretch ρ N B := fun u => z (mem_filter.mp u).2.2.1
  simp only [q,t,b,r,false_or,↓reduceIte]
  exact h.stamped _ a (lt_of_not_ge z)

/-! Names are persistent across real posts, except the newly transmitted old rank. -/
theorem label_chain (h : w.Labeled ρ N u names extras)
    (d : Delayed.Chain w.afterHubs L w.fixedOld u v₀ t) :
    w.Labeled ρ N v₀ names extras := by
  refine ⟨h.source,?_,h.vacant⟩
  intro i a l
  have r := h.stamped _ a l
  by_cases b : extras i.val = 0
  · rw [ite_eq_left b] at r ⊢
    exact ⟨(d.kept r.1).1,r.2.trans (d.kept r.1).2.2.symm⟩
  rwa [ite_eq_right b] at r ⊢

theorem label_mark (f : Function.Injective ρ)
    (h : w.Labeled ρ (ρ i₁) u names extras) (e : t ≠ 0) :
    w.Labeled ρ (ρ i₁+1) u (store names (i₁.val+2) t) (store extras i₁.val t) := by
  refine ⟨(store_other _ _ (by omega)).trans h.source,?_,?_⟩
  · intro i a l
    by_cases b : i = i₁
    · subst i
      simp only [store_same,ite_eq_right e]
    have r := Fin.val_ne_of_ne b
    rw [store_other extras _ r,store_other names _ (show i.val+2 ≠ i₁.val+2 by omega)]
    exact h.stamped _ a (lt_of_le_of_ne (Nat.le_of_lt_succ l) (mt (@f i i₁) b))
  intro i a l
  have n : i ≠ i₁ := fun h => by subst i; omega
  rw [store_other _ _ (Fin.val_ne_of_ne n)]
  exact h.vacant _ a (by omega)

/-! Index the first old active axis at the old pivot. An opening part has only its pivot active, so any nonempty answer still points inside the queried child. -/
section
variable {tips : Mem ℕ} {g₀ : w.peel.Tops} {s₀ : Strip F}

structure HeadsAt (ρ : Fin n → ℕ) (tips : Mem ℕ) : Prop where
  valid : ∀ j : Fin n, tips j.val ≠ 0 → ∃ i, w.guide.active i ∧
    w.guide.stage.pin i = j ∧ tips j.val = i.val+1
  head : ∀ i, w.guide.active i → ∃ j, w.guide.active j ∧
    w.parts.ofAxis j = w.parts.ofAxis i ∧ ρ j ≤ ρ i ∧
    tips (w.guide.stage.pin i).val = j.val+1

def Begun (tips : Mem ℕ) (A : Posted F (Fin n)) (g : w.peel.Tops) :=
  ∃ i : Fin n, tips (Reserve.addr w.afterHubs g) = i.val+1 ∧ A.used i

theorem head_own (h : w.HeadsAt ρ tips)
    (e : tips (Reserve.addr w.afterHubs g₀) = i₁.val+1) :
    w.afterHubs.ofAxis i₁ = g₀ := by
  obtain ⟨i,a,y,q⟩ := h.valid (w.afterHubs.hub g₀) (by change tips (Reserve.addr _ _) ≠ 0;omega)
  have v : i = i₁ := Fin.ext (Nat.add_right_cancel (q.symm.trans e))
  subst i
  by_cases c : w.opening (w.parts.ofAxis i₁)
  · have k : w.guide.stage.pin i₁ = i₁ := w.returns.sole c a
    rw [← k,y,w.afterHubs.own]
  have k : w.afterHubs.hub (w.afterHubs.ofAxis i₁) = w.guide.stage.pin i₁ :=
    (Released.kept w.peel c).1
  exact (w.afterHubs.own _).symm.trans ((congrArg w.afterHubs.ofAxis (k.trans y)).trans
    (w.afterHubs.own _))

theorem begun_live (h : w.HeadsAt ρ tips) (f : Delayed.Frame V u.M u.L u.order)
    (a : w.Begun tips u.L g₀) : (u.M g₀).live := by
  obtain ⟨i,p,l⟩ := a
  rw [← w.head_own h p]
  exact (f.permits _ l).1

/-! A positive timestamp detects whether the stored old head has been written. This needs no copy of the old order. -/
def isBegun (s : Strip F) (tips : Mem ℕ) (j : ℕ) :=
  decide (tips j ≠ 0) && decide (0 < whenOn s (tips j-1))

theorem begun_test (d : w.Spliced J S G ρ N u) (h : w.HeadsAt ρ tips)
    (C : Mem (ℕ × F)) (g : w.peel.Tops) :
    isBegun ((J,G),u.next,C) tips (Reserve.addr w.afterHubs g) = true ↔
      w.Begun tips u.L g := by
  simp only [isBegun,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨r,p⟩
    obtain ⟨i,_,_,q⟩ := h.valid (w.afterHubs.hub g) r
    refine ⟨i,q,?_⟩
    change tips (Reserve.addr w.afterHubs g) = _ at q
    rw [q,Nat.add_sub_cancel,whenOn,w.splice_stamp d] at p
    exact by_contra fun z => by rw [ite_eq_right z] at p;omega
  rintro ⟨i,q,h⟩
  rw [q,Nat.add_sub_cancel,whenOn,w.splice_stamp d,ite_eq_left h]
  exact ⟨Nat.succ_ne_zero _,Nat.zero_lt_of_lt (w.splice_order d i h)⟩

/-! Detect the held head through one charged forward-time query. -/
theorem paid_isBegun {I : Type*} {x : I → X} {T : I → ℝ}
    {S : I → Strip F} {E : I → Mem ℕ} {R : I → ℕ}
    (s : Paid F x S T) (a : Paid F x E T) (r : Paid F x R T)
    (e : ∀ i, (access (S i).1.1:ℝ) ≤ T i) :
    Paid F x (fun i => isBegun (S i) (E i) (R i)) T := by
  have g : Budget T := fun i => (access_budget (fun j => (S j).1.1) i).trans (e i)
  have n := (a.pair r).thenFixed (Fixed.left.get Fixed.right) g
  have w := paid_when s (n.thenFixed (Fixed.var.dec (.num 1)) g) e
  have p := Fixed.var (F:=F) (X:=ℕ × ℕ)
  have y := (n.pair w).thenFixed ((p.fst.eq (.num 0)).neg.both ((Fixed.num 0).lt p.snd)) g
  apply y.congr;intro j
  simp [isBegun]

/-! A part woken silently passes its first old active axis. This witnesses a positive timestamp for the old head. -/
theorem crossed_head (f : Function.Injective ρ) (e : w.HeadsAt ρ tips)
    (d : w.Passed ρ old pins N u names B v₀ p₀)
    (s : w.BeforeDead ρ N u) (c : w.Clear ρ Z₀ Q u N B)
    (j : Fin n) (z : ¬(u.M (w.afterHubs.ofAxis j)).live)
    (l : (v₀.M (w.afterHubs.ofAxis j)).live) :
    w.Begun tips v₀.L (w.afterHubs.ofAxis j) ∧
      w.afterHubs.hub (w.afterHubs.ofAxis j) = w.guide.stage.pin j := by
  obtain ⟨i,r,y⟩ := (((w.span_region f d j).1.mp l).resolve_left z)
  have q := (c i r).1
  have h := w.parent_of_child y
  have a : ¬w.opening (w.parts.ofAxis j) := by rw [h];exact q
  obtain ⟨_,b,_,g⟩ := mem_filter.mp r
  obtain ⟨k,p,o,m,t⟩ := e.head _ b
  have w₀ := (Released.kept w.peel a).1
  refine ⟨⟨k,?_,(w.span_values f d k).1.mpr (.inl ?_)⟩,w₀⟩
  · rw [Reserve.addr,y,show w.afterHubs.hub (w.afterHubs.ofAxis i) = w.guide.stage.pin i
        from (Released.kept w.peel q).1]
    exact t
  have z₀ : N ≤ ρ k := le_of_not_gt fun v =>
    s j a z ⟨k,p,v,o.trans h.symm⟩
  exact mem_filter.mpr ⟨mem_univ _,p,z₀,m.trans_lt g⟩

end

end NR53.Front.Look
