import GMP.Time.Search.BandRead

/-!
# Reading the direct bit of a marked singleton

For repeated addresses the first matching token suffices. At a
leaf all ranks in that slot are identical. At a nonleaf the stored
bit is ignored, and the entire slot is deferred to the next level.
-/

namespace GMP.Search.Geometry

open GMP.Cost GMP.Shell GMP.Cluster GMP.Queries.Digit

abbrev Cell := Bool × Bool

def matchSlot (a j : ℕ) := Cost.bind (Cost.div a 2) fun u => Cost.eq u j

def tryToken (a j : ℕ) (rest : Unit → Run (Bool × ℕ)) :=
  branch (matchSlot a j) (fun _ => ret (true,a)) rest

def pick (y : Four) (j : ℕ) :=
  tryToken y.1 j fun _ =>
  tryToken y.2.1 j fun _ =>
  tryToken y.2.2.1 j fun _ =>
  tryToken y.2.2.2 j fun _ =>
  ret (false,0)

def leafBit (N c a : ℕ) : Run Cell :=
  Cost.bind (Cost.le c N) fun h =>
  Cost.bind (low a) fun b =>
  ret (h,b)

theorem exprPick : Expr Bit (fun z : Four × ℕ => pick z.1 z.2) := by
  unfold pick tryToken matchSlot
  certify_cost

theorem exprLeafBit : Expr Bit (fun z : ℕ × ℕ × ℕ => leafBit z.1 z.2.1 z.2.2) := by
  unfold leafBit
  certify_cost [exprLow (F := Bit)]

theorem tryToken_eq (a j : ℕ) (rest : Unit → Run (Bool × ℕ)) :
    tryToken a j rest =
      if a/2 = j then ((true,a),4) else ((rest ()).1,(rest ()).2+4) := by
  by_cases h : a/2 = j <;> simp [tryToken,matchSlot,Cost.bind,Cost.div,Cost.eq,branch,ret,h]
  omega

theorem pick_spec (y : Four) (j : ℕ) :
    let r := pick y j
    r.2 ≤ 16 ∧ (r.1.1 = true ↔ selected y j) ∧
      (r.1.1 = true → listed y r.1.2 ∧ r.1.2/2 = j) := by
  have found : selected y j ↔ y.1/2 = j ∨ y.2.1/2 = j ∨ y.2.2.1/2 = j ∨ y.2.2.2/2 = j := by
    refine ⟨?_,?_⟩
    · rintro ⟨a,h,ea⟩
      rcases h with rfl|rfl|rfl|rfl <;> simp [ea]
    rintro (h|h|h|h)
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr (.inl rfl),h⟩
    · exact ⟨_,.inr (.inr (.inl rfl)),h⟩
    exact ⟨_,.inr (.inr (.inr rfl)),h⟩
  simp only [pick,tryToken_eq,ret,found,listed]
  split_ifs <;> simp_all

theorem leafBit_price (N c a : ℕ) : (leafBit N c a).2 = 6 := rfl

theorem leafBit_flag (N c a : ℕ) : (leafBit N c a).1.1 = true ↔ c ≤ N := decide_eq_true_iff

theorem bit_of_token (s : Store) {N e : ℕ} (p : Ink) (d i : ℕ) (he : e ≤ N) :
    flag ((low (token s d i p e)).1 = true) = wash s p e := by
  rw [token,(prepend_spec _ _).2.1]
  exact (paint_spec s N p _ he).1

variable {s : Store} {p : Ink} {N K H d i j e a : ℕ}

theorem pick_value (L : Layout s N K H) (hi : i ≤ K) (mem : owns s i e)
    (he : e ≤ N) (small : childAt s d i (place s d i e) ≤ N)
    (listedAt : listed (tokens s d i p) a) (eq : a/2 = place s d i e) :
    flag ((low a).1 = true) = wash s p e := by
  obtain ⟨f,_,rfl⟩ := (listed_map _ _ _).mp listedAt
  have atF := (token_place s d i p f).symm.trans eq
  have inF : owns s i f := by
    by_contra no
    have none : (span s i f).1 ≠ true := mt (span_spec _ _ _).1.mp no
    rw [place_eq mem,place,ite_eq_right none] at atF
    contradiction
  have next := located L hi inF d
  rw [atF] at next
  have same := leaf_unique L small next (located L hi mem d)
  rw [same]
  exact bit_of_token _ _ _ _ he

end GMP.Search.Geometry

