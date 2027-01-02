import NR53.SwiftMap

/-! The only nonzero writes in a transfer pass come from active old axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Reserve.Strand
variable {tips : Mem ℕ} {roots src : Ids} {i' : Fin n}
variable {S₁ : Mem ℕ} {p₉ : ℕ → ℕ × ℕ} {k₉ a₉ : ℕ}
variable {g₉ : Log.Book}
variable {a₀ : TagTable} {r₉ : Redirect w s g₉ src}

theorem Tagged.inj (h : Tagged w a₀) (a : w.guide.active i) (b : w.guide.active i')
    (e : a₀.2.1 (i.val+2) = a₀.2.1 (i'.val+2)) : i = i' := by
  have z := congrArg a₀.2.2 e
  rw [h.read i a,h.read i' b] at z
  exact Fin.ext (Nat.add_right_cancel z)

theorem Redirect.from_axis (r : Redirect w s g₉ src) (a : TagTable) (b : Bool)
    (q : Reserve.occurs src k₉) :
    oldTag b a s g₉ k₉ = (0,0) ∨
      ∃ i : Fin n, i.val = k₉ ∧ w.guide.active i ∧
        oldTag b a s g₉ k₉ = tagPair b (successorCode s (i.val+2)) (a.2.1 (i.val+2)) := by
  let j : Fin n := ⟨k₉,r.small _ q⟩
  by_cases e : Log.member g₉ k₉ = true
  · exact .inr ⟨j,rfl,(r.active j).mp e,ite_eq_left e⟩
  exact .inl (ite_eq_right e)

theorem Redirect.eq_at (r : Redirect w s g₉ src) (a : TagTable) (b : Bool)
    (q : w.guide.active i) :
    oldTag b a s g₉ i.val = tagPair b (successorCode s (i.val+2)) (a.2.1 (i.val+2)) :=
  ite_eq_left ((r.active i).mpr q)

/-! Every old handle retains its entry through the fresh allocation pass. Each newly allocated handle has its assigned owner. -/
theorem fresh_read_low (a : TagTable) (src : Ids) (k : ℕ) (e : k < a.1) :
    (freshTags a src).2 k = a.2.2 k :=
  scatter_away _ (fun i _ => show a.1+i ≠ k by omega)

theorem fresh_read_high (a : TagTable) (h : Reserve.occurs src k₉) :
    (freshTags a src).2 (a.1+k₉) = k₉+2 :=
  scatter_hit (p₉:=newTag false a) _ h rfl
    (fun i _ d => Nat.add_left_cancel (show a.1+i = a.1+k₉ from d))

theorem fresh_assign (a : TagTable) (h : Reserve.occurs src k₉) :
    (freshTags a src).1 (k₉+2) = a.1+k₉ :=
  scatter_hit (p₉:=newTag true a) _ h rfl
    (fun i _ d => Nat.add_right_cancel (show i+2 = k₉+2 from d))

theorem fresh_keep (a : TagTable) (h : ¬Reserve.occurs src k₉) :
    (freshTags a src).1 (k₉+2) = a.2.1 (k₉+2) := by
  apply scatter_away
  intro i u d
  have e : i = k₉ := Nat.add_right_cancel (show i+2 = k₉+2 from d)
  exact h (e ▸ u)

/-! The inverse lookup for every active old handle yields the transferred code, including references that were never touched. -/
theorem Redirect.owner (r : Redirect w s g₉ src) (h : Tagged w a₀)
    (v : w.guide.active i) :
    (shiftTags n a₀ s g₉ src).2.2 (a₀.2.1 (i.val+2)) = successorCode s (i.val+2) := by
  have u := h.range i v
  have t (k : ℕ) (q : Reserve.occurs src k)
      (e : (oldTag false a₀ s g₉ k).1 = a₀.2.1 (i.val+2)) : k = i.val := by
    rcases r.from_axis a₀ false q with z|⟨j,f,b,z⟩
    · rw [z] at e
      change 0 = _ at e
      omega
    rw [z] at e
    exact f.symm.trans (congrArg Fin.val (h.inj b v e))
  change scatterSlot (freshTags a₀ src).2 (oldTag false a₀ s g₉) src _ = _
  by_cases b : Reserve.occurs src i.val
  · have e := r.eq_at a₀ false v
    rw [scatter_hit _ b (show (oldTag false a₀ s g₉ i.val).1 = a₀.2.1 (i.val+2) from congrArg Prod.fst e) t,e]
    rfl
  rw [scatter_away _ (fun k q e => b ((t k q e) ▸ q)),fresh_read_low _ _ _ u.2,
    h.read i v,r.outside i v b]

/-! A fresh handle is out of range of the second pass and still decodes to its new owner. -/
theorem Redirect.fresh_owner (r : Redirect w s g₉ src) (h : Tagged w a₀)
    (b : Reserve.occurs src k₉) :
    (shiftTags n a₀ s g₉ src).2.2 (a₀.1+k₉) = k₉+2 := by
  change scatterSlot (freshTags a₀ src).2 (oldTag false a₀ s g₉) src _ = _
  refine Eq.trans (scatter_away _ ?_) (fresh_read_high _ b)
  intro i u d
  rcases r.from_axis a₀ false u with z|⟨j,_,v,z⟩
  · rw [z] at d
    change 0 = _ at d
    have := h.start
    omega
  rw [z] at d
  change a₀.2.1 (j.val+2) = _ at d
  have := h.range j v
  omega

/-! Zero and one are fixed in both directions even if an inactive entry produces the dummy write at zero. -/
theorem same_slot (a : Mem ℕ) (u : a k₉ = k₉)
    (d : ∀ i, Reserve.occurs src i → (p₉ i).1 = k₉ → (p₉ i).2 = k₉) :
    scatterSlot a p₉ src k₉ = k₉ := by
  rcases scatter_cases a p₉ src k₉ with ⟨_,q⟩|⟨i,b,t,z⟩
  · exact q.trans u
  exact z.trans (d i b t)

theorem Redirect.tiny (r : Redirect w s g₉ src) (h : Tagged w a₀) (t : k₉ < 2) :
    (shiftTags n a₀ s g₉ src).2.1 k₉ = k₉ ∧ (shiftTags n a₀ s g₉ src).2.2 k₉ = k₉ := by
  have v : a₀.2.1 k₉ = k₉ ∧ a₀.2.2 k₉ = k₉ := by
    interval_cases k₉
    · exact h.zero
    exact h.one
  have u (b : Bool) (j : ℕ) (q : Reserve.occurs src j) (e : (oldTag b a₀ s g₉ j).1 = k₉) :
      (oldTag b a₀ s g₉ j).2 = k₉ := by
    rcases r.from_axis a₀ b q with z|⟨i,_,a,z⟩
    · rw [z] at e ⊢
      exact e
    obtain ⟨l,f⟩ := r.image i a
    have := h.range i a
    rw [z,f] at e
    cases b <;> simp only [tagPair,Bool.false_eq_true,↓reduceIte] at e <;> omega
  have e : (freshTags a₀ src).1 k₉ = k₉ :=
    (scatter_away (p₉:=newTag true a₀) _ (fun i _ => show i+2 ≠ k₉ by omega)).trans v.1
  exact ⟨same_slot _ e (u true),
    same_slot _ ((fresh_read_low a₀ src k₉ (t.trans_le h.start)).trans v.2) (u false)⟩

/-! A forward entry may come from either pass. In both cases its handle is in range and decodes back to the same axis. -/
theorem Redirect.read (r : Redirect w s g₉ src) (h : Tagged w a₀)
    (z : ¬Reserve.occurs src i.val → w.guide.active i) :
    let a := shiftTags n a₀ s g₉ src
    2 ≤ a.2.1 (i.val+2) ∧ a.2.1 (i.val+2) < a.1 ∧ a.2.2 (a.2.1 (i.val+2)) = i.val+2 := by
  let a := shiftTags n a₀ s g₉ src
  have old (j : Fin n) (b : w.guide.active j)
      (f : a.2.1 (i.val+2) = a₀.2.1 (j.val+2)) (e : successorCode s (j.val+2) = i.val+2) :
      2 ≤ a.2.1 (i.val+2) ∧ a.2.1 (i.val+2) < a.1 ∧ a.2.2 (a.2.1 (i.val+2)) = i.val+2 := by
    rw [f]
    have v := h.range _ b
    exact ⟨v.1,v.2.trans_le (Nat.le_add_right ..),(r.owner h b).trans e⟩
  rcases scatter_cases (freshTags a₀ src).1 (oldTag true a₀ s g₉) src (i.val+2)
    with ⟨_,q⟩|⟨k,b,t,f⟩
  · change a.2.1 (i.val+2) = _ at q
    by_cases d : Reserve.occurs src i.val
    · rw [fresh_assign _ d] at q
      dsimp only
      change 2 ≤ a.2.1 (i.val+2) ∧ a.2.1 (i.val+2) < a.1 ∧ a.2.2 (a.2.1 (i.val+2)) = _
      rw [q]
      exact ⟨h.start.trans (Nat.le_add_right ..),Nat.add_lt_add_left i.isLt _,r.fresh_owner h d⟩
    exact old i (z d) (q.trans (fresh_keep _ d)) (r.outside i (z d) d)
  rcases r.from_axis a₀ true b with v|⟨j,_,g,v⟩
  · rw [v] at t
    change 0 = i.val+2 at t
    omega
  rw [v] at f t
  exact old j g f t

/-! The two scalar lookup tables are valid for the next state after one sparse execution. -/
section

include y in
theorem Scanned.tagged (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (q : Log.Listed roots w.openingRoots)
    (b : roots.1 ≤ w.openingRoots.card) (h : Tagged w a₀) :
    Tagged y (shiftTags n a₀ s c.tree (c.changesAt s roots).1) := by
  have f := p.redirect y r q b
  have d (i : Fin n) (a : y.guide.active i) :=
    f.read h (i:=i) (fun t => (p.frozen y r q t).mpr a)
  exact ⟨h.start.trans (Nat.le_add_right ..),f.tiny h (by decide),f.tiny h (by decide),
    fun i a => ⟨(d i a).1,(d i a).2.1⟩,fun i a => (d i a).2.2⟩

end

/-! A single reference lookup suffices for any previously saved parent, even when the parent changes number. -/
section

include y in
theorem Scanned.tag_time (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (roots : Ids) (a : TagTable) :
    tagWork ((n,a),s,c.tree,(c.changesAt s roots).1) ≤ c.surcharge roots := by
  apply le_trans _ (p.front_charge y r roots)
  apply Nat.mul_le_mul_left
  dsimp only
  rw [p.complete.2.2.1]
  have := c.access_room.1
  omega

end

end NR53.Front.Look.ScanEnv
