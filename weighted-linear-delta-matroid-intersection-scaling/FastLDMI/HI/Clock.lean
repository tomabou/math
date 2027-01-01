import FastLDMI.HI.SafeInsert

/-!
# Maintaining certificates while the search clock runs

At initialization each input endpoint has price one. Inserting an
auxiliary pair leaves every old price unchanged. A completed round
charges one unit to each current blossom projected onto its interior.
Unseen, entrance and labeled vertices have respective changes 0, 1
and -1 before charging this interior contribution.
-/

namespace FastLDMI.HI
open LDMI Finset Sum

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Field K] {B : Mat (V T I R) K} {a : Finset R} {L : CutList (V T I R)}
    {p : V T I R → ℤ} {d : ℕ}

def initialPrice : V T I R → ℤ
  | .inr (.inl (.inl _)) | .inr (.inr (.inl _)) => 1
  | _ => 0

theorem safe_start (B : Mat (V T I R) K) : Safe B ∅ [] initialPrice 0 := by
  refine ⟨by simp,fun _ => by simp [initialPrice,root], fun _ => rfl, by simp, ?_⟩
  have nn : ∀ x : V T I R, 0 ≤ initialPrice x := by
    rintro (_|((_|_)|(_|_))) <;> simp [initialPrice]
  exact fun x y _ => add_nonneg (nn x) (nn y)

theorem ProperCut.mono {C : Finset (V T I R)} {b : Finset R}
    (h : ProperCut a C) (ab : a ⊆ b) : ProperCut b C := by
  obtain ⟨j,e,c,hj,sub,hc,rfl⟩ := h
  exact ⟨j,e,c,ab hj,sub.trans ab,hc,rfl⟩

theorem Safe.fresh {j : R} (h : Safe B a L p d) (hj : j ∉ a) :
    Clear L (bud j) ∧ Clear L (tip j) := by
  constructor <;> intro e he
  · obtain ⟨r,f,b,hr,sub,nb,eq⟩ := h.proper e he
    rw [eq]
    simp
    exact fun bad => hj (sub bad)
  · obtain ⟨r,f,b,hr,sub,nb,eq⟩ := h.proper e he
    have ne : j ≠ r := by grind
    have no : j ∉ b := fun bad => hj (sub bad)
    rw [eq]
    simp [tip,slots,no,ne]

theorem Safe.insert {j : R} {H : Finset (V T I R)} {c g : V T I R}
    (h : Safe B a L p d) (hj : j ∉ a) (ins : Insertion B H (bud j) (tip j) c g)
    (eq : ∀ x ∈ H, Edge B c x → p x = p g ∧ Clear L x) :
    Safe (insertPair B H (bud j) (tip j) c g) (insert j a) L
      (revised p (bud j) (tip j) g) d := by
  obtain ⟨cb,cr⟩ := h.fresh hj
  have hi : GoodInsert B H (bud j) (tip j) c g L p := ⟨ins,h.lower,cb,cr,eq⟩
  refine ⟨fun _ he => (h.proper _ he).mono (subset_insert ..),?_,?_,?_,fun _ _ => hi.lower⟩
  · intro u
    rw [revised_old (by simp [root,bud]) (by simp [root,tip]),h.terminal]
  · intro i
    rw [revised_old (by simp [fst,bud]) (by simp [fst,tip]),
        revised_old (by simp [snd,bud]) (by simp [snd,tip]),h.real]
  · intro k hk
    rcases mem_insert.mp hk with rfl|mem
    · rw [cb.zero cr]
      simp [revised,bud,tip]
    have ne : k ≠ j := by grind
    rw [revised_old (by simp [bud,ne]) (by simp [bud,tip]),
        revised_old (by simp [bud,tip]) (by simp [tip,ne]),h.auxiliary k mem]

end FastLDMI.HI
