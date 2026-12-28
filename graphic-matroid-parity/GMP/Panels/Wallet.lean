import GMP.Panels.Zones

/-!
# Amortized sibling traversals for all successful commitments
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Dispatch Stack Ancestry Finset

variable {R S : Type} {n h : ℕ} {b c : Book} {order : Order n} {x y : Fin n}
  {N : Names n R} {B : Board R} {p z : Positions (Fin n)}
  {xs : List (Fin n)} {o : Owners n} {j : Log} {t t' : Timing}
  {f : Cuts.Map n} {u v : Front (Fin n)} {V : Board (Fin n)}
  {g : Board.Copies V B N.unit} {path : B.Path h} {m : Board.Footprints g path u}

def harvest (b : Book) (order : Order n) (xs : List (Fin n)) :=
  xs.toFinset.biUnion (zone b order)

theorem mem_harvest : x ∈ harvest b order xs ↔ ∃ y ∈ xs, x ∈ zone b order y := by
  simp [harvest]

structure Fresh (b : Book) (order : Order n) (xs : List (Fin n)) : Prop where
  on : ∀ y ∈ xs, allowed b.2 y.val = true
  apart : xs.Pairwise (fun x y => y ∉ zone b order x)

theorem Fresh.harvested (fresh : Fresh b order xs) :
    harvest b order xs ⊆ wallet b order := by
  intro x hx
  obtain ⟨y,hy,inY⟩ := mem_harvest.mp hx
  exact mem_wallet.mpr ⟨y,fresh.on y hy,inY⟩

theorem Fresh.width_le (groups : Partition b order) (fresh : Fresh b order xs) :
    width b xs ≤ (harvest b order xs).card := by
  induction xs with
  | nil => simp [width]
  | cons x xs ih =>
    obtain ⟨outside,rest⟩ := List.pairwise_cons.mp fresh.apart
    have no : Disjoint (zone b order x) (harvest b order xs) := by
      apply disjoint_left.mpr
      intro a hx hxs
      obtain ⟨y,hy,ay⟩ := mem_harvest.mp hxs
      exact disjoint_left.mp (groups.far (outside _ hy)) hx ay
    have e : harvest b order (x::xs) = zone b order x ∪ harvest b order xs := by
      ext a
      simp [mem_harvest]
    rw [e,card_union_of_disjoint no]
    exact Nat.add_le_add (groups.count x)
      (ih ⟨fun y hy => fresh.on y (List.mem_cons_of_mem _ hy),rest⟩)

theorem harvest_subset (b : Book) (order : Order n) (xs : List (Fin n))
    (o : Owners n) (a : Ledger) (w : Policy) :
    harvest b order xs ⊆ exclusions b w o order a xs := by
  induction xs generalizing a with
  | nil => simp [harvest]
  | cons x xs ih =>
    intro z hz
    rw [exclusions]
    obtain ⟨y,hy,inY⟩ := mem_harvest.mp hz
    rcases List.mem_cons.mp hy with rfl|hy
    · exact mem_union_left _ (mem_union_left _ inY)
    · exact mem_union_right _ (ih _ (mem_harvest.mpr ⟨y,hy,inY⟩))

theorem Changes.wallet {X : Finset (Fin n)} (changed : Changes m b c X v)
    (order : Order n) : Commit.wallet c order ⊆ Commit.wallet b order := by
  intro x hx
  obtain ⟨y,hy,inY⟩ := mem_wallet.mp hx
  refine mem_wallet.mpr ⟨y,((changed.access y).mp hy).1,?_⟩
  have e : c.info y.val = b.info y.val := by rw [Book.info,Book.info,changed.layout]
  unfold zone orbit at inY ⊢
  rw [e] at inY
  exact inY

theorem Changes.disjoint (changed : Changes m b c (barred o order f j b xs t t') v)
    (groups : Partition b order) : Disjoint (harvest b order xs) (Commit.wallet c order) := by
  apply disjoint_left.mpr
  intro x h k
  obtain ⟨y,hy,xy⟩ := mem_harvest.mp h
  obtain ⟨z,hz,xz⟩ := mem_wallet.mp k
  have e : c.info z.val = b.info z.val := by rw [Book.info,Book.info,changed.layout]
  unfold zone orbit at xz
  rw [e] at xz
  have on : z ∈ zone b order y := by
    rw [← (groups.same _ _ xy).1]
    exact groups.near xz
  apply ((changed.access z).mp hz).2
  exact mem_union_left _ (harvest_subset b order xs o j.1.2 j.1.1
    (mem_harvest.mpr ⟨y,hy,on⟩))

def savings (price : ℕ) (b : Book) (order : Order n) :=
  (4*price+68)*(wallet b order).card

theorem Changes.save (changed : Changes m b c (barred o order f j b (sequenceOf z h) t t') v)
    (groups : Partition b order) (fresh : Fresh b order (sequenceOf z h))
    (corr : Corridor N B h b order p h z) (F : Funds S) (cap : ℕ) :
    workload F b p z h cap + savings F.price c order ≤
      savings F.price b order + cap + 420*(h+1) + 2*F.price*h*h := by
  have both := Finset.card_le_card (union_subset fresh.harvested (changed.wallet order))
  rw [card_union_of_disjoint (changed.disjoint groups)] at both
  have le := Nat.mul_le_mul_left (4*F.price+68)
    ((Nat.add_le_add_right (fresh.width_le groups) _).trans both)
  rw [Nat.mul_add] at le
  have bill := workload_le (corr.width groups) F cap
  unfold savings
  omega

end GMP.Panels.Commit
