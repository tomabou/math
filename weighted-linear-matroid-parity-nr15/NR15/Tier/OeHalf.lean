import NR15.Tier.OdScale
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

namespace Schedule
variable (q : Schedule n u k) {c d : Fin k} {i j : Fin (2*k)}
include q


theorem before (o : i = lo d)
    (a : j < i) : q.point j < q.low d := by
  subst i
  obtain ⟨c,rfl|rfl⟩ := dichotomy j
  · rw [q.point_lo]
    exact lt_of_le_of_lt (q.le _) (q.earlier (by simp only [Fin.lt_def,lo] at a;omega))
  · rw [q.point_hi]
    exact q.earlier (by simp only [Fin.lt_def,lo,hi] at a;omega)

theorem early (a : j < hi d) : q.point j ≤ q.low d := by
  rcases (show j ≤ lo d from by simp only [Fin.le_def,Fin.lt_def,lo,hi] at a ⊢;omega).eq_or_lt with s | b
  · rw [s,q.point_lo]
  exact (q.before rfl b).le

theorem point_mono : Monotone q.point := by
  intro j i l
  rcases l.eq_or_lt with rfl|l
  · exact le_rfl
  obtain ⟨c,rfl|rfl⟩ := dichotomy i
  · rw [q.point_lo]
    exact (q.before rfl l).le
  rw [q.point_hi]
  exact (q.early l).trans (q.le _)

def fields (i : Fin (2*k)) :=
  (field n u (q.point i)).disjSum (field n u (q.point i))

def coreAt (i : Fin (2*k)) :=
  let c : Fin k := ⟨i.val / 2,by omega⟩
  if i = lo c then (core n u (q.low c)).disjSum (core n u (q.low c))
  else (field n u (q.high c)).disjSum (field n u (q.low c))

def black (n : ℕ) (u : Supply F) := (shade n u).disjSum (∅ : Finset (Fin n))

theorem core_lo (c : Fin k) :
    q.coreAt (lo c) = (core n u (q.low c)).disjSum (core n u (q.low c)) := by
  unfold coreAt
  dsimp only
  rw [show (⟨(lo c).val / 2,_⟩ : Fin k) = c by apply Fin.ext; simp only [lo];omega,ite_eq_left rfl]

theorem core_hi (c : Fin k) :
    q.coreAt (hi c) =
      (field n u (q.high c)).disjSum (field n u (q.low c)) := by
  unfold coreAt
  dsimp only
  rw [show (⟨(hi c).val / 2,_⟩ : Fin k) = c by apply Fin.ext; simp only [hi];omega,
    ite_eq_right (by simp only [ne_eq,Fin.ext_iff,lo,hi];omega)]

omit q in
theorem both {S T : Finset (Fin n)} (e : Disjoint S T) :
    Disjoint (S.disjSum S) (T.disjSum T) := by
  refine disjoint_left.mpr ?_
  rintro (a|a) s t
  · exact disjoint_left.mp e (inl_mem_disjSum.mp s) (inl_mem_disjSum.mp t)
  exact disjoint_left.mp e (inr_mem_disjSum.mp s) (inr_mem_disjSum.mp t)

omit q in
theorem rows (S : Finset (Fin n)) (u : Supply F) :
    (S.disjSum S ∩ black n u).card = (S ∩ shade n u).card := by
  have j : S.disjSum S ∩ black n u =
      (S ∩ shade n u).disjSum (∅ : Finset (Fin n)) := by
    ext a
    cases a <;> simp [black]
  simp [j]

theorem lined : Bonds.Lined q.fields := by
  constructor
  · intro i
    obtain ⟨a,f⟩ := q.h.laminar.live (q.point i)
    exact ⟨Sum.inl a,inl_mem_disjSum.mpr f⟩
  intro i j f g
  have c : field n u (q.point i) ⊆ field n u (q.point j) := by
    rcases (q.point_mono f.le).eq_or_lt with v|v
    · rw [v]
    exact q.h.laminar.overlap _ _ v (fun b => g (both b))
  exact disjSum_mono c c

theorem halves : Bonds.Halves q.fields q.coreAt (black n u) := by
  constructor
  · intro i
    obtain ⟨c,rfl|rfl⟩ := dichotomy i
    · rw [q.core_lo,fields,q.point_lo]
      exact disjSum_mono (q.h.halves.child _) (q.h.halves.child _)
    rw [q.core_hi,fields,q.point_hi]
    exact disjSum_mono Subset.rfl (q.sub (q.le c) ((q.beginAt _).trans (q.endAt _).symm))
  intro i j v e
  have g : field n u (q.point i) ⊆ field n u (q.point j) :=
    fun _ h => inl_mem_disjSum.mp (e (inl_mem_disjSum.mpr h))
  obtain ⟨c,rfl|rfl⟩ := dichotomy j
  · rw [q.core_lo]
    rw [q.point_lo] at g
    rcases q.h.halves.layer _ _ (q.before rfl v) g with y | ⟨d,r⟩
    · exact Or.inl (disjSum_mono y y)
    refine Or.inr ⟨both d,?_⟩
    simpa only [fields,q.point_lo,rows] using r
  left
  rw [q.core_hi]
  rw [q.point_hi] at g
  refine disjSum_mono g ?_
  have a : field n u (q.low c) ⊆ field n u (q.high c) :=
    q.sub (q.le c) ((q.beginAt c).trans (q.endAt c).symm)
  rcases (q.early v).eq_or_lt with d|d
  · rw [d]
  refine q.h.laminar.overlap _ _ d (fun e => ?_)
  obtain ⟨i,u₀⟩ := q.active (q.point i)
  have r := (mem_inter.mp u₀).1
  have k : i ∈ field n u (q.high c) ∩ shade n u :=
    mem_inter.mpr ⟨g r,(mem_inter.mp u₀).2⟩
  rw [q.level _ _ ((q.endAt c).trans (q.beginAt c).symm)] at k
  exact disjoint_left.mp e r (mem_inter.mp k).1

def forest (x : Option (Fin (2*k))) := Bonds.region q.lined q.halves x

def volume := (q.forest none).m

theorem width (x : Option (Fin (2*k))) :
    (q.forest x).N = (n+n)+(2*k+2*k)+1 := Bonds.width _ _

theorem size : q.volume = (shade n u).card + 2*k + 1 := by
  rw [volume,forest,Bonds.size]
  simp [black]

end Schedule
end Fast
end NR53.Recovery.Mid.Fir
