import GMP.Cluster.Rake.Merge

/-!
# A descending rake and compression round

Old clusters have names at most b, the number of records at the start
of the round. A new cluster cannot be processed a second time before
the next round. The invariant rules out an untouched legal pair after
both of its positions have been scanned.
-/

namespace GMP.Cluster.Rake

structure Available (a : Slots) (b x y : ℕ) : Prop where
  legal : Legal a x y
  upper : (a x).id ≤ b
  lower : (a y).id ≤ b

structure Round (b i : ℕ) (a : Slots) : Prop where
  pending : ∀ z, z ≤ i → Live a z → (a z).id ≤ b
  scanned : ∀ z, i < z → ∀ w, ¬ Available a b z w

variable {N b c i x y : ℕ} {a : Slots}

theorem Indexed.starts (h : Indexed N b a) : Round b N a := by
  refine ⟨fun z _ => h.cap z,?_⟩
  intro z high w hit
  exact high.not_ge (h.bound _ hit.legal.child.1).2

theorem Round.skip (r : Round b (i+1) a) (none : ∀ y, ¬ Available a b (i+1) y) :
    Round b i a := by
  refine ⟨fun z hz => r.pending z (by omega),?_⟩
  intro z hz
  rcases (Nat.succ_le_of_lt hz).eq_or_lt with eq|strict
  · exact eq ▸ none
  exact r.scanned _ strict

theorem Round.move (r : Round b (i+1) a) (h : Arbor N a)
    (p : Legal a (i+1) y) (new : b < c) :
    Round b i (change a (i+1) y c) := by
  have xy := (h.below _ _ p.child).1
  have pos : 0 < c := (Nat.zero_le _).trans_lt new
  constructor
  · intro z hz live
    have old := ((h.live_change p pos _).mp live).1
    rw [unchanged (by omega) (by omega)]
    exact r.pending _ (by omega) old
  intro z hz w hit
  obtain ⟨ok,upper,lower⟩ := hit
  have neq : z ≠ i+1 := by
    rintro rfl
    rw [changed,replace_id] at upper
    omega
  obtain ⟨ny,⟨edge,nwy⟩|⟨eq,_⟩⟩ := (h.arc p pos _ _).mp ok.child
  · have less := (h.below _ _ edge).1
    have nw : w ≠ i+1 := by omega
    rw [unchanged neq ny] at upper
    rw [unchanged nw nwy] at lower
    apply r.scanned z (by omega) w
    have leaf := ok.leaf
    rw [unchanged neq ny,unchanged nw nwy] at leaf
    exact ⟨⟨edge,leaf⟩,upper,lower⟩
  exact neq eq

def pick (s l r : Stub) (b : ℕ) : ℕ :=
  if s.id = 0 ∨ s.left = 0 then 0 else
  if s.right = 0 then
    if l.id ≤ b then s.left else 0
  else if l.id ≤ b ∧ l.left = 0 then s.left
  else if r.id ≤ b ∧ r.left = 0 then s.right
  else 0

def choice (a : Slots) (b x : ℕ) := pick (a x) (a (a x).left) (a (a x).right) b

theorem choose (h : Arbor N a) (old : Live a x → (a x).id ≤ b) :
    (choice a b x = 0 ∧ ∀ y, ¬ Available a b x y) ∨
    (choice a b x ≠ 0 ∧ Available a b x (choice a b x)) := by
  unfold choice pick
  split
  · next bad =>
      refine .inl ⟨rfl,?_⟩
      intro y p
      rcases bad with none | leaf
      · exact p.legal.child.1.ne' none
      exact h.no_child leaf p.legal.child
  next ok =>
    have live : Live a x := Nat.pos_of_ne_zero (fun eq => ok (.inl eq))
    have positive := Nat.pos_of_ne_zero (show (a x).left ≠ 0 from fun eq => ok (.inr eq))
    have left : Child a x (a x).left := ⟨live,positive,.inl rfl⟩
    split
    · next unary =>
        split
        · next bound => exact .inr ⟨positive.ne',⟨left,fun ne => (ne unary).elim⟩,old live,bound⟩
        next bad =>
          refine .inl ⟨rfl,?_⟩
          intro y p
          have pos := p.legal.child.2.1
          have either := p.legal.child.2.2
          have eq : y = (a x).left := by omega
          exact bad (eq ▸ p.lower)
    next binary =>
      have right : Child a x (a x).right := ⟨live,Nat.pos_of_ne_zero binary,.inr rfl⟩
      split
      · next ok => exact .inr ⟨positive.ne',⟨left,fun _ => ok.2⟩,old live,ok.1⟩
      next noLeft =>
        split
        · next ok => exact .inr ⟨binary,⟨right,fun _ => ok.2⟩,old live,ok.1⟩
        next noRight =>
          refine .inl ⟨rfl,?_⟩
          intro y p
          rcases p.legal.child.2.2 with rfl|rfl
          · exact noLeft ⟨p.lower,p.legal.leaf binary⟩
          exact noRight ⟨p.lower,p.legal.leaf binary⟩

end GMP.Cluster.Rake
