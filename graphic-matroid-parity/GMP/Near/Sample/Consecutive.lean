import GMP.Near.Sample.Region

/-!
# Generating the retained vertices in constant work per sample

The first occurrence names a sampled leaf. A consecutive pair across
the two child intervals names a fork. Both events are unique.
-/

namespace GMP.Near.Sample

open GMP.Cluster

def First (t : Tape) (G j : ℕ) :=
  j < count t.size G ∧ (j = 0 ∨ sample t G (j-1) ≠ sample t G j)

structure Gap (s : Store) (t : Tape) (G r i j : ℕ) : Prop where
  valid : j+1 < count t.size G
  first : (sample t G j).1 = r
  second : (sample t G (j+1)).1 = r
  left : owns s (node s i).left (sample t G j).2
  right : owns s (node s i).right (sample t G (j+1)).2

variable {s : Store} {t : Tape} {N K H G R r i j a b e : ℕ}

theorem First.noEarlier (v : First t G b) (h : Ordered R N t) (pos : 0 < G) (lt : a < b) :
    sample t G a ≠ sample t G b := by
  intro eq
  have val := h.between (u := b-1) pos v.1 (by omega) (by omega) (congrArg Prod.fst eq)
  have old : sample t G (b-1) = sample t G b := by
    rw [eq] at val
    exact Prod.ext val.1 (le_antisymm val.2.2 val.2.1)
  exact v.2.elim (fun zero => by omega) (fun no => no old)

theorem First.unique (u : First t G a) (v : First t G b)
    (h : Ordered R N t) (pos : 0 < G) (eq : sample t G a = sample t G b) : a = b := by
  rcases lt_trichotomy a b with l|yes|r
  · exact (v.noEarlier h pos l eq).elim
  · exact yes
  exact (u.noEarlier h pos r eq.symm).elim

theorem marked.first (h : marked t G r e) : ∃ j, First t G j ∧ sample t G j = (r,e) := by
  classical
  let p := fun j => j < count t.size G ∧ sample t G j = (r,e)
  have yes : ∃ j, p j := h
  let j := Nat.find yes
  obtain ⟨lt,eq⟩ := Nat.find_spec yes
  refine ⟨j,⟨lt,?_⟩,eq⟩
  by_cases z : j = 0
  · exact .inl z
  right
  intro prev
  have earlier : j ≤ j-1 := Nat.find_min' yes ⟨(Nat.sub_le j 1).trans_lt lt,prev.trans eq⟩
  omega

theorem transition {P : ℕ → Prop} (l : a ≤ b) (first : P a) (last : ¬ P b) :
    ∃ j, a ≤ j ∧ j < b ∧ P j ∧ ¬ P (j+1) := by
  induction b with
  | zero => exact (last (Nat.eq_zero_of_le_zero l ▸ first)).elim
  | succ b ih =>
    by_cases yes : P b
    · by_cases le : a ≤ b
      · exact ⟨b,le,Nat.lt_succ_self _,yes,last⟩
      exact (last ((show a = b+1 by omega) ▸ first)).elim
    have le : a ≤ b := by
      by_contra! lt
      exact last ((show a = b+1 by omega) ▸ first)
    obtain ⟨j,start,lt,p,q⟩ := ih le yes
    exact ⟨j,start,lt.trans (Nat.lt_succ_self _),p,q⟩

theorem Gap.exists (h : Ordered R N t) (pos : 0 < G) (p : Physical s N K H)
    (hi : Valid K i) (big : N < i) (left : hit s t G r (node s i).left)
    (right : hit s t G r (node s i).right) : ∃ j, Gap s t G r i j := by
  obtain ⟨e,⟨a,ha,ea⟩,l⟩ := left
  obtain ⟨f,⟨b,hb,eb⟩,u⟩ := right
  obtain ⟨oe,lo⟩ := (p.left hi big).mp l
  obtain ⟨of',up⟩ := (p.right hi big).mp u
  have same : (sample t G a).1 = (sample t G b).1 := by rw [ea,eb]
  have ab := h.lt pos ha same (by rw [ea,eb]; exact lo.trans_le up)
  let P := fun j => (sample t G j).2 < middle s i
  obtain ⟨j,start,stop,low,high⟩ := transition (P := P) ab.le
    (by unfold P; rw [ea]; exact lo) (by unfold P; rw [eb]; exact up.not_gt)
  have bounded (x : ℕ) (ax : a ≤ x) (xb : x ≤ b) :
      (sample t G x).1 = r ∧ owns s i (sample t G x).2 := by
    have bound := h.between pos hb ax xb same
    rw [ea,eb] at bound
    exact ⟨bound.1,owns_between oe of' bound.2.1 bound.2.2⟩
  obtain ⟨r₁,a₁⟩ := bounded j start stop.le
  obtain ⟨r₂,a₂⟩ := bounded (j+1) (by omega) stop
  exact ⟨j,Nat.lt_of_le_of_lt stop hb,r₁,r₂,(p.left hi big).mpr ⟨a₁,low⟩,
    (p.right hi big).mpr ⟨a₂,le_of_not_gt high⟩⟩

theorem Gap.noLater (u : Gap s t G r i a) (v : Gap s t G r i b)
    (h : Ordered R N t) (pos : 0 < G) (p : Physical s N K H)
    (hi : Valid K i) (big : N < i) : ¬ a < b := by
  intro l
  have lo := ((p.right hi big).mp u.right).2
  have up := ((p.left hi big).mp v.left).2
  rcases h.sample_order pos (show a+1 ≤ b from l) (Nat.lt_of_succ_lt v.valid) with lt|⟨_,le⟩
  · exact lt.ne (u.second.trans v.first.symm)
  exact up.not_ge (lo.trans le)

theorem Gap.unique (u : Gap s t G r i a) (v : Gap s t G r i b)
    (h : Ordered R N t) (pos : 0 < G) (p : Physical s N K H)
    (hi : Valid K i) (big : N < i) : a = b :=
  le_antisymm (le_of_not_gt (v.noLater u h pos p hi big))
    (le_of_not_gt (u.noLater v h pos p hi big))

end GMP.Near.Sample
