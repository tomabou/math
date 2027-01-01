import FastLDMI.Blocking.Rack

/-! Full iteration of ascending grades. The retained lists for the
low grades serve as the shared tail of the growing output. -/

namespace FastLDMI.Blocking.Layers
open Sparse Forest MM
open Sparse.Step (fee)

abbrev Book (K : Type) (n d : ℕ) := List (Shelf (Fin n) (Fin d) K)
abbrev Run (K : Type) (n d : ℕ) := Book K n d × List (Arc (Fin n))

variable {K : Type} [Field K] [DecidableEq K] {n d : ℕ}

def lower (g : Fin n → ℤ) (P : Steps (Fin n)) (rows : Fin n → Word.Short K d)
    (b : ℤ) : ℕ → Result (Book K n d)
  | 0 => ⟨[],2+1⟩
  | k+1 =>
    let L := lower g P rows b k
    let t := b+(k:ℤ)+1
    let r := lowRun g P rows t
    ⟨(t,r.value)::L.value,2+2+1+L.cost+4+2+r.cost+2+3⟩

def assemble (A : Mat K n) (T : Cols n) (m : Fin n → Fin n) (g : Fin n → ℤ)
    (P : Steps (Fin n)) (a : Fin n → Bool) (rows : Fin n → Word.Short K d)
    (D : ℤ) (h : ℕ) (L : Book K n d) (F : List (Arc (Fin n))) : ℕ → Result (Run K n d)
  | 0 => ⟨(L,F),2+2⟩
  | k+1 =>
    let w := assemble A T m g P a rows D h L F k
    let t := (h:ℤ)+(k:ℤ)+1
    let r := riseRun A T m g P a rows D t w.value.2
    ⟨((t,r.value.1)::w.value.1,r.value.2),2+2+1+w.cost+5+3+r.cost+3+3+2+2⟩

variable {R : Records (Fin n) K} {T : Cols n} {P : Steps (Fin n)}
    {o : Fin n} {h j k : ℕ} {L : Book K n d} {F : List (Arc (Fin n))}
    {rows : Fin n → Word.Short K d}

theorem lower_spec (a : Plane R o h) (p : Seen R o P h) (le : R.g o + (k:ℤ) ≤ h)
    (rows : Fin n → Word.Short K d) :
    let r := lower R.g P rows (R.g o) k
    Rack R o rows (R.g o) k r.value ∧
    r.cost ≤ 2001*((k+1)*(1+n))*(fee n+fee d) := by
  have f := fee_ge n
  induction k with
  | zero =>
    exact ⟨.nil,by simp only [lower,zero_add,one_mul,mul_add,mul_one,add_mul,mul_assoc]; omega⟩
  | succ k ih =>
    obtain ⟨w,b⟩ := ih (by omega)
    obtain ⟨u,c⟩ := lowRun_spec a p (t := R.g o + (k:ℤ)+1) (by omega) rows
    refine ⟨w.add u,?_⟩
    simp only [lower,mul_add,add_mul,mul_assoc,mul_one,one_mul] at b c ⊢
    omega

theorem assemble_spec (a : Plane R o h) (p : Seen R o P h) (u : Listed R.A T)
    (b : FitPair R o rows) (v : Net R P ((h:ℤ)+1) F)
    (q : Rack R o rows (R.g o) j L) (eq : R.g o + (j:ℤ) = h)
    (le : k ≤ j) :
    let r := assemble R.A T R.m R.g P (active R.m P) rows R.D h L F k
    Rack R o rows (R.g o) (j+k) r.value.1 ∧
    (k < j → Net R P ((h:ℤ)+(k:ℤ)+1) r.value.2) ∧
    r.cost ≤ 19001*((k+1)*(1+n) + window T R.g h k + window T (reflected R) h k)*(fee n+fee d) := by
  have f := fee_ge n
  induction k with
  | zero =>
    simp only [assemble,window_zero,add_zero,zero_add,Nat.cast_zero,one_mul]
    exact ⟨q,fun _ => v,by simp only [mul_add,mul_one,add_mul,mul_assoc]; omega⟩
  | succ k ih =>
    obtain ⟨r,s,bd⟩ := ih (by omega)
    obtain ⟨y,t,c⟩ := riseRun_spec a p (s (by omega)) u (by omega) b
    simp only [assemble,Nat.cast_succ,← add_assoc (h:ℤ),window_succ]
    refine ⟨?_,fun klt => t (by have := a.even; omega),?_⟩
    · have e : (h:ℤ)+(k:ℤ)+1 = R.g o + ((j+k:ℕ):ℤ) + 1 := by omega
      rw [e] at y ⊢
      exact r.add y
    simp only [mul_add,add_mul,mul_assoc,mul_one,one_mul] at c bd ⊢
    omega

end FastLDMI.Blocking.Layers
