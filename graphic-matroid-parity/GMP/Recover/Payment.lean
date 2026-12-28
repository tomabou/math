import GMP.Recover.Triple

/-!
# Exact amortized charge of a trial

The sum of the three original price bounds covers all changes of
credit. The extra constant is the certified bound of the directory
expression plus the branch, sequencing and binary-field costs.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Near.Fixed

variable {S : Type} {f : S → Directory} (v : View Bit f) (E : Entry S)

def Funds.renew (F : Funds S) (c : ℕ) : Funds S :=
  ⟨F.valid,F.credit,3 * F.price + c + 14⟩

theorem Charge.raise {F : Funds S} {s t : S} {a k : ℕ} (p : Charge F s t a k) (c : ℕ) :
    Charge (F.renew c) s t a k := ⟨p.valid,p.cost⟩

variable {R : Type} {n : ℕ} {N : Names n R} {B : Board R}


variable {E} {F : Funds S} {d c : ℕ} {b : Bool} {i : Index n} {x y z : Fin n}

theorem ordinary_read (v : View Bit f) (c : ℕ) {j : Index n}
    (ok : Reads E F N B d i j) :
    Reads (corrected v E) (F.renew c) N B d i j := by
  intro s valid
  obtain ⟨paid,val⟩ := ok s valid
  refine ⟨(paid.raise c).pad ?_,val⟩
  dsimp [Funds.renew,corrected]
  omega

theorem trial_read (v : View Bit f)
    (rate : ∀ arg, (routeCode.run arg).2 ≤ c)
    (next : ∀ s, F.valid s → route (f s,b,x.val) = (y.val,z.val))
    (one : Touch E F N B d b (false,x) i)
    (two : Touch E F N B d b (false,y) i)
    (three : Touch E F N B d b (false,z) i) :
    TrialTouch (corrected v E) (F.renew c) d b (false,x) i
      (strand B.A b (N.unit x) (N.atFlag i) + strand B.A b (N.unit y) (N.atFlag i)
        + strand B.A b (N.unit z) (N.atFlag i)) := by
  intro s valid
  have loc : (pick f (s,d,b,address (false,x),address i)).1 = (y.val,z.val) :=
    (routeCode.value _).trans (next s valid)
  have cap : (pick f (s,d,b,address (false,x),address i)).2 ≤ c := rate _
  obtain ⟨p,hp⟩ := one.run valid
  obtain ⟨q,hq⟩ := two.run p.valid
  obtain ⟨r,hr⟩ := three.run q.valid
  dsimp only [corrected]
  rw [triple_eq,loc]
  refine ⟨?_,?_⟩
  · apply ((p.combine (q.combine r)).raise c).pad
    dsimp only [address,Funds.renew] at cap ⊢
    omega
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hp hq) hr

end GMP.Panels.Commit

