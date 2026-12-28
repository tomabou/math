import GMP.Queries.Schedule.Header

/-!
# Five uses of a calendar read
-/

namespace GMP.Queries.Schedule

open GMP.Cost Levels
open Keys (Bit)

variable {Z : Type} {p : Clock Z} {v : Kind} {j b h L t m : ℕ} {s : Frame} {z : Z}

def fee (h b : ℕ) := b+128+12*h

structure Seen (p : Clock Z) (z : Z) (s : Frame) (L h t b : ℕ) : Prop where
  fields : (p z).1 = (packet s L h,t)
  time : (p z).2 ≤ b
  top : s.top ≤ h
  ratio : s.step ≤ h

theorem Seen.fetched (r : Seen p z s L h t b) (v : Kind) (j : ℕ) :
    let q := fetch p v j z
    q.1 = (z,(packet s L h,t),sizes s v (s.W v j)) ∧ q.2+7 ≤ fee h b := by
  obtain ⟨val,cost⟩ := compute_spec s v j L h
  simp only [fetch,Cost.bind,r.fields,val,ret]
  refine ⟨True.intro,?_⟩
  have := r.time
  have := r.top
  have := r.ratio
  unfold fee
  omega

theorem Seen.header (r : Seen p z s L h t b) (v : Kind) (j m : ℕ) :
    Stack.Sized (header p v j) z (s.layout v (s.W v j) m h).E (fee h b) := by
  obtain ⟨x,y⟩ := r.fetched v j
  constructor <;> simp only [Schedule.header,Cost.bind,x,ret]
  · rfl
  · omega

theorem Seen.size (r : Seen p z s L h t b) (v : Kind) (j : ℕ) :
    (size p v j z).1 = (z,h,L,s.H v (s.W v j),s.K v) ∧
    (size p v j z).2 ≤ fee h b := by
  obtain ⟨x,y⟩ := r.fetched v j
  simp only [Schedule.size,Cost.bind,x,ret]
  exact ⟨rfl,by omega⟩

theorem Seen.past (r : Seen p z s L h t b) (v : Kind) (j : ℕ) :
    (past p v j z).1 = (z,s.C,s.K v) ∧ (past p v j z).2 ≤ fee h b := by
  obtain ⟨x,y⟩ := r.fetched v j
  simp only [Schedule.past,Cost.bind,x,ret]
  exact ⟨rfl,by omega⟩

theorem Seen.now (r : Seen p z s L h t b) (v : Kind) (j : ℕ) :
    (now p v j z).1 = (z,s.C,s.D v) ∧ (now p v j z).2 ≤ fee h b := by
  obtain ⟨x,y⟩ := r.fetched v j
  simp only [Schedule.now,Cost.bind,x,ret]
  exact ⟨rfl,by omega⟩

theorem Seen.boundary (r : Seen p z s L h t b) (v : Kind) (j : ℕ) :
    (boundary p v j z).1 = (z,decide (s.W v j ∣ t+1)) ∧
    (boundary p v j z).2 ≤ fee h b := by
  obtain ⟨x,y⟩ := r.fetched v j
  simp only [Schedule.boundary,Cost.bind,x,ret,Cost.eq,Cost.add,Cost.mod,sizes]
  exact ⟨by simp [Nat.dvd_iff_mod_eq_zero],by omega⟩

theorem Seen.bits (r : Seen p z s L h t b) :
    (bits p z).1 = (z,h) ∧ (bits p z).2 ≤ fee h b := by
  simp only [Schedule.bits,Cost.bind,r.fields,ret]
  exact ⟨rfl,by have := r.time; unfold fee; omega⟩

end GMP.Queries.Schedule
