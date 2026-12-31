import Rank2.UniformForest.Panels

/-! Merge the ordered streams of two panels in constant time by
offsetting the second range. The two may share physical columns. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}

variable {I J : Type} {iOrder : I → ℕ} {jOrder : J → ℕ}

variable {s : Sight A Y} {l : Layout Y} {o : Ref Y}
    {e : I → Line m} {d : ℕ}


namespace Stream

def merge (s : Stream I) (t : Stream J) : Stream (I ⊕ J) :=
  ⟨_, Fin.append (Sum.inl ∘ s.get) (Sum.inr ∘ t.get)⟩

theorem Sorted.merge {s : Stream I} {t : Stream J} {k : J → ℕ}
    (hs : s.Sorted (columnKey ∘ e)) (ht : t.Sorted k) :
    (s.merge t).Sorted (roll e k) := by
  constructor
  · intro i j
    refine Fin.addCases (m:=s.size) (n:=t.size) ?_ ?_ i <;> clear i <;> intro i
    · refine Fin.addCases (m:=s.size) (n:=t.size) ?_ ?_ j <;> clear j <;> intro j hj
      · simp only [Stream.merge,Function.comp_apply,Fin.append_left,roll,Sum.elim_inl]
        exact hs.strict hj
      · simp only [Stream.merge,Function.comp_apply,Fin.append_left,Fin.append_right,
          roll,Sum.elim_inl,Sum.elim_inr]
        exact lt_of_lt_of_le (show columnKey (e (s.get i)) < 2*m from
          Online.Address.lt _) (Nat.le_add_right ..)
    · refine Fin.addCases (m:=s.size) (n:=t.size) ?_ ?_ j <;> clear j <;> intro j hj
      · change s.size+i.val < j.val at hj
        omega
      · simp only [Stream.merge,Function.comp_apply,Fin.append_right,roll,Sum.elim_inr]
        exact Nat.add_lt_add_left (ht.strict (Nat.lt_of_add_lt_add_left hj)) _

  · rintro (i|j)
    · obtain ⟨a,rfl⟩ := hs.onto i
      exact ⟨a.castAdd t.size,by simp [Stream.merge]⟩
    · obtain ⟨a,rfl⟩ := ht.onto j
      exact ⟨a.natAdd s.size,by simp [Stream.merge]⟩

theorem plane_sorted {s : Stream I} (h : s.Sorted iOrder) :
    (s.plane ⟨2,id⟩).Sorted (fun t => 2*iOrder t.1+t.2.val) := by
  constructor
  · intro i j hij
    change 2*iOrder (s.get i.divNat)+i.modNat.val < 2*iOrder (s.get j.divNat)+j.modNat.val
    have hp : i.val/2 ≤ j.val/2 := Nat.div_le_div_right (Nat.le_of_lt hij)
    rcases hp.eq_or_lt with he | he
    · rw [show i.divNat = j.divNat from Fin.ext he]
      exact Nat.add_lt_add_left (show i.val%2 < j.val%2 by omega) _
    have hw : iOrder (s.get i.divNat) < iOrder (s.get j.divNat) := h.strict he
    have hn : i.modNat.val < 2 := i.modNat.isLt
    omega
  · rintro ⟨i,d⟩
    obtain ⟨a,rfl⟩ := h.onto i
    refine ⟨finProdFinEquiv (a,d),?_⟩
    exact congrArg (fun v => (s.get v.1,v.2))
      (finProdFinEquiv.symm_apply_apply (a,d))

end Stream
end Queue
end Rank2.UniformForest
