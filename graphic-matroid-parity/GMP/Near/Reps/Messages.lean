import GMP.Near.Reps.Summary

/-!
# Durable records for representatives and cross edges

An edge and a representative are kept in distinct dynamic indices.
The key contains the four-dimensional product index and the current
clock. The final two entries identify the actual positions.
-/

namespace GMP.Near.Reps

open GMP.Near.Cell

abbrev Reports := Bool → Geo.Tag → Prop
abbrev Request := ℕ → Prop
abbrev Message := Bool × ℕ × ℕ × ℕ

def Timely (p : Palette) (t : Geo.Tag) :=
  mark p t.2.2.1 ≤ t.2.1 ∧ mark p t.2.2.2 ≤ t.2.1

def Witness (R : Reports) (p : Palette) (b : Bool) (a i j : ℕ) :=
  ∃ l, R b (a,l,i,j) ∧ mark p i ≤ l ∧ mark p j ≤ l

def At (d : Chart) (p : Palette) (a i : ℕ) :=
  i < Cell.length d ∧ 0 < hue p i ∧
    ∃ q, Valid d.1 q ∧ number d.1 q = a ∧ rank (point d i) q

def Sound (d : Chart) (p : Palette) (b : Bool) (a i j : ℕ) :=
  At d p a i ∧ At d p a j ∧ (b = true → i = j)

def Safe (d : Chart) (p : Palette) (m : Message) :=
  ∀ i j, m.2.2.1 = i+1 → m.2.2.2 = j+1 → Sound d p m.1 m.2.1 i j

def Issued (Q : Request) (R : Reports) (p : Palette) (m : Message) :=
  ∀ i j, m.2.2.1 = i+1 → m.2.2.2 = j+1 →
    (m.1 = true → Q m.2.1) → Witness R p m.1 m.2.1 i j

def Extends (R T : Reports) := ∀ b t, R b t → T b t

def stamp (p : Palette) (m : Message) : Geo.Tag :=
  (m.2.1,p.1,m.2.2.1-1,m.2.2.2-1)

variable {d : Chart} {p : Palette} {m : Message} {b : Bool} {R T U : Reports} {Q : Request}
  {t : Geo.Tag} {a i j k c l : ℕ} {u : Node}

theorem Extends.refl (R : Reports) : Extends R R := fun _ _ h => h

theorem Extends.trans (f : Extends R T) (g : Extends T U) : Extends R U :=
  fun _ _ h => g _ _ (f _ _ h)

theorem Witness.extend (h : Witness R p b a i j) (f : Extends R T) :
    Witness T p b a i j := by
  obtain ⟨l,r,z⟩ := h
  exact ⟨l,f _ _ r,z⟩

theorem Witness.keep (h : Witness R p b a i j) (x : k ≠ i) (y : k ≠ j) (c : ℕ) :
    Witness R (change p k c) b a i j := by
  obtain ⟨l,r,s,t⟩ := h
  exact ⟨l,r,(mark_keep x).trans_le s,(mark_keep y).trans_le t⟩

theorem Issued.extend (h : Issued Q R p m) (f : Extends R T) :
    Issued Q T p m := fun i j x y q => (h i j x y q).extend f

theorem Safe.issue (g : Ready (Cell.length d) p) (h : Safe d p m)
    (r : R m.1 (stamp p m)) : Issued Q R p m := by
  intro i j x y _
  have good := h i j x y
  simp only [stamp,x,y,Nat.add_sub_cancel] at r
  exact ⟨p.1,r,g.marked _ good.1.1,g.marked _ good.2.1.1⟩

theorem Inside.located (h : Inside d p u i) (v : Cell.Legal d.1 u) :
    At d p (number d.1 u.1) i :=
  ⟨h.1,h.2.2,u.1,v.1,rfl,h.2.1.1⟩

theorem At.keep (h : At d p a i) (ne : k ≠ i) (c : ℕ) : At d (change p k c) a i :=
  ⟨h.1,(hue_keep ne).symm ▸ h.2.1,h.2.2⟩

theorem departed (g : Ready (Cell.length d) p) (hk : k < Cell.length d)
    (hl : l ≤ p.1) (fresh : mark (change p k c) i ≤ l) : k ≠ i := by
  intro e
  subst i
  rw [g.stamp hk c] at fresh
  omega

theorem Sound.keep (g : Ready (Cell.length d) p) (hk : k < Cell.length d) (hl : l ≤ p.1)
    (fresh : Timely (change p k c) (a,l,i,j)) (h : Sound d p b a i j) :
    Sound d (change p k c) b a i j :=
  ⟨h.1.keep (departed g hk hl fresh.1) c,h.2.1.keep (departed g hk hl fresh.2) c,h.2.2⟩

theorem Timely.back (g : Ready (Cell.length d) p) (hk : k < Cell.length d)
    (hl : t.2.1 ≤ p.1) (fresh : Timely (change p k c) t) : Timely p t :=
  ⟨(mark_keep (s := p) (c := c) (departed g hk hl fresh.1)).symm.trans_le fresh.1,
   (mark_keep (s := p) (c := c) (departed g hk hl fresh.2)).symm.trans_le fresh.2⟩

end GMP.Near.Reps

/-!
# One fixed frame of two representatives and four cross edges
-/

namespace GMP.Near.Reps

open GMP.Near.Cell GMP.Near.Fixed GMP.Queries.Digit

abbrev Frame := ℕ × Picks × Picks × Picks

def entry (q : Picks) (k : ℕ) := if k = 0 then q.1 else q.2

def message (f : Frame) (k : ℕ) : Message :=
  if k < 2 then (true,f.1,entry f.2.1 k,entry f.2.1 k)
  else (false,f.1,entry f.2.2.1 ((k-2)/2),entry f.2.2.2 ((k-2)%2))

def messageFormula : Formula Bit (fun v : Frame × ℕ => message v.1 v.2) := by fixed_formula

def AllSafe (d : Chart) (p : Palette) (f : Frame) :=
  ∀ k < 6, Safe d p (message f k)

def Sent (Q : Request) (R : Reports) (p : Palette) (f : Frame) :=
  ∀ k < 6, Issued Q R p (message f k)

def Located (d : Chart) (p : Palette) (a : ℕ) (q : Picks) :=
  ∀ i, Has q i → At d p a i

variable {d : Chart} {p : Palette} {u : Node} {a i j k : ℕ} {q l r : Picks}
  {R T : Reports} {Q : Request}

theorem has_entry (h : entry q k = i+1) : Has q i := by
  unfold entry at h
  split at h
  · exact Or.inl h
  exact Or.inr h

theorem pick_entry (h : Has q i) : ∃ k < 2, entry q k = i+1 := by
  rcases h with h|h
  · exact ⟨0,by decide,h⟩
  exact ⟨1,by decide,h⟩

theorem Summary.located (s : Summary d p u q) (v : Cell.Legal d.1 u) :
    Located d p (number d.1 u.1) q := fun i h => (s.inside i h).located v

theorem Located.none (d : Chart) (p : Palette) (a : ℕ) : Located d p a (0,0) := by
  intro i h
  simp [Has] at h

theorem safe_all (s : Located d p a q) (x : Located d p a l) (y : Located d p a r) :
    AllSafe d p (a,q,l,r) := by
  intro k _ i j
  unfold message
  split
  · intro h t
    have eq := Nat.add_right_cancel (h.symm.trans t)
    exact ⟨s _ (has_entry h),s _ (has_entry t),fun _ => eq⟩
  intro h t
  exact ⟨x _ (has_entry h),y _ (has_entry t),by simp⟩

theorem Sent.rep (s : Sent Q R p (a,q,l,r)) (active : Q a) (hi : Has q i) :
    Witness R p true a i i := by
  obtain ⟨k,lt,e⟩ := pick_entry hi
  have h := s k (by omega)
  rw [message,ite_eq_left lt] at h
  exact h i i e e (fun _ => active)

theorem Sent.edge (s : Sent Q R p (a,q,l,r)) (hi : Has l i) (hj : Has r j) :
    Witness R p false a i j := by
  obtain ⟨x,hx,e⟩ := pick_entry hi
  obtain ⟨y,hy,f⟩ := pick_entry hj
  have h := s (2+(2*x+y)) (by omega)
  rw [message,ite_eq_right (by omega),Nat.add_sub_cancel_left,
    show (2*x+y)/2 = x by omega,show (2*x+y)%2 = y by omega] at h
  exact h i j e f (by simp)

end GMP.Near.Reps

/-!
# Emitting messages and accounting for dynamic index credits
-/

namespace GMP.Near.Reps

open GMP.Near.Cell GMP.Queries.Digit GMP.Cost GMP.Reduction.ArrayCode

abbrev Work (E : Type) := E × Palette × Message
abbrev Task (E : Type) := E × Palette × Frame

structure Sink (E S : Type) where
  push : Work E × S → Run S
  checked : Checked Bit (fun v => keep v.1 (push v))

structure Ledger (S : Type) where
  reserve : Palette → S → ℕ → ℕ → Prop
  reports : S → Reports
  requested : Request

structure Law {E S : Type} (d : Chart) (g : Sink E S) (e : E) (L : Ledger S) (A : ℕ) : Prop where
  trim : ∀ p s t b r, L.reserve p s t b → r ≤ t → L.reserve p s r b
  paint : ∀ p s t b, L.reserve p s t b → Ready (Cell.length d) p →
    ∀ i < Cell.length d, ∀ c ≤ Cell.length d, L.reserve (change p i c) s t b
  push : ∀ p s t b, L.reserve p s (t+1) b → Ready (Cell.length d) p →
    ∀ m, Safe d p m →
      let z := g.push ((e,p,m),s)
      ∃ b', L.reserve p z.1 t b' ∧ z.2+b' ≤ b+A ∧ Extends (L.reports s) (L.reports z.1) ∧
        Issued L.requested (L.reports z.1) p m

namespace Sink

variable {E S : Type} (g : Sink E S)

abbrev Iter (E S : Type) := ℕ × Task E × S

def body (k : ℕ) (x : Task E) (s : S) :=
  Cost.bind (messageFormula.run (x.2.2,k)) fun m => g.push ((x.1,x.2.1,m),s)

def run (z : Task E × S) := Cost.loop 6 (fun k => g.body k z.1) z.2

theorem checkedBody :
    Checked Bit (fun z : Iter E S => keep z.2.1 (g.body z.1 z.2.1 z.2.2)) := by
  have pre : Move Bit (fun z : Iter E S × Message =>
      (z.1.2.1.2.2,(z.1.2.1.1,z.1.2.1.2.1,z.2),z.1.2.2)) := by certify_cost
  have post : Move Bit (fun z : Frame × Work E × S =>
      ((z.2.1.1,z.2.1.2.1,z.1),z.2.2)) := by certify_cost
  exact letKeep (e := fun z : Iter E S => z.2.1)
    (.input (by certify_cost) messageFormula.check) (.output (.input pre (.frame g.checked)) post)

theorem checkedRun : Checked Bit (fun z => keep z.1 (g.run z)) :=
  checkedLoop (body := g.body) (.lit .index 6) g.checkedBody

end Sink
end GMP.Near.Reps

namespace GMP.Near.Reps

open GMP.Near.Cell GMP.Cost

variable {E S : Type} {d : Chart} {g : Sink E S} {L : Ledger S} {e : E}
  {A C k t b : ℕ} {s y : S} {p : Palette} {f : Frame}

def Overhead (C : ℕ) := ∀ v, (messageFormula.run v).2 ≤ C
theorem overhead : ∃ C, Overhead C := messageFormula.bounded

def charges (A C : ℕ) := 6*(A+C+1+2)+1

def Delivered (L : Ledger S) (p : Palette) (r : ℕ) (s : S) (f : Frame)
    (k : ℕ) (z : S) (b : ℕ) :=
  L.reserve p z (r-k) b ∧ Extends (L.reports s) (L.reports z) ∧
  ∀ j < k, Issued L.requested (L.reports z) p (message f j)

theorem Law.delivery (law : Law d g e L A) (price : Overhead C)
    (safe : AllSafe d p f) (a : Ready (Cell.length d) p)
    (lo : k < 6) (old : Delivered L p (t+6) s f k y b) :
    let z := g.body k (e,p,f) y
    ∃ b', Delivered L p (t+6) s f (k+1) z.1 b' ∧ z.2+b' ≤ b+(A+C+1) := by
  obtain ⟨h,r,is⟩ := old
  rw [show t+6-k = t+6-(k+1)+1 by omega] at h
  obtain ⟨b',ok,pay,ext,u⟩ := law.push _ _ _ _ h a _ (safe k lo)
  have cost := price (f,k)
  simp only [Sink.body,Cost.bind,messageFormula.value]
  refine ⟨b',⟨ok,r.trans ext,?_⟩,by omega⟩
  intro j hj
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|low
  · exact u
  exact (is _ low).extend ext

theorem Law.deliver (law : Law d g e L A) (price : Overhead C)
    (safe : AllSafe d p f) (a : Ready (Cell.length d) p) (h : L.reserve p s (t+6) b) :
    let z := g.run ((e,p,f),s)
    ∃ b', L.reserve p z.1 t b' ∧ z.2+b' ≤ b+charges A C ∧
      Extends (L.reports s) (L.reports z.1) ∧ Sent L.requested (L.reports z.1) p f := by
  have init : Delivered L p (t+6) s f 0 s b :=
    ⟨h,Extends.refl _,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  obtain ⟨b',⟨ok,e',is⟩,cost⟩ := Color.paid_loop
    (n := 6) (c := A+C+1) (f := fun k => g.body k (e,p,f))
    (Delivered L p (t+6) s f) init
    (fun _ hk _ _ old => law.delivery price safe a hk old)
  rw [Nat.add_sub_cancel] at ok
  exact ⟨b',ok,cost,e',is⟩

end GMP.Near.Reps
