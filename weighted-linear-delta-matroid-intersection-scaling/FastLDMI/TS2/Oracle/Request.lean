import FastLDMI.TS2.Projection.Clip
import FastLDMI.TS2.Flat.Main

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Oracle

open Recursive
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  fill fill_val fill_time cell cell_val cell_time)
variable {K : Type} [Field K] {m n k c l N C : ℕ} {A : PairTable m K}
    {α g : Labels m → K} {d : Finset (Fin m)} {w : Fin m → ℕ}
    {D : Finset (Labels m)} {Q : Fin n → Finset (Labels m)}
    {s : Slots (Fin m)} {B : Matrix (Fin m) (Fin m) K} {f : Fin m → K}

def home (m : ℕ) : Labels m → Labels m := fun j => inl (index j)

theorem binary (m : ℕ) : Binary (home m) := by
  refine ⟨fun i => rfl,fun i => ⟨inr (index i),⟨rfl,Sum.inl_ne_inr⟩,?_⟩⟩
  rintro (j|j) ⟨v,h⟩
  · exact (h rfl).elim
  exact congrArg inr (Sum.inl.inj v)

theorem whole (d : Finset (Fin m)) : Whole (home m) (d.disjSum d) := by
  rintro (i|i) x (j|j) y
  all_goals
    have e : j = i := Sum.inl.inj y
    subst j
    simpa using x

def extract (D : Finset (Labels m)) := D.toRight

theorem joins (z : Whole (home m) D) : (extract D).disjSum (extract D) = D := by
  ext (i|i)
  · simp only [extract,inl_mem_disjSum,mem_toRight]
    exact ⟨fun x => z _ x _ rfl,fun x => z _ x _ rfl⟩
  simp [extract]

theorem clean (p : Legal A) : Clean (home m) A univ := by
  refine ⟨binary _,p.alt,fun _ _ _ _ => mem_univ _,?_⟩
  intro t _ w r
  have h := p.none _ (show Reg A ((extract t).disjSum (extract t)) by rw [joins w];exact r)
  rw [←joins w,h]
  simp

/-- Candidate supports for an ordinary priced one-source problem.
An always failing support is harmless and can be used for padding. -/
structure Offers (A : PairTable m K) (α : Labels m → K) (w : Fin m → ℕ)
    (Q : Fin n → Finset (Labels m)) : Prop where
  valid : ∀ i, Whole (home m) (Q i)
  covers : ∀ d : Finset (Fin m), ∀ g, KernelTest A (d.disjSum d) α g →
    ∃ i, KernelTest A (Q i) α g ∧ Compress.score w d ≤ Compress.score w (extract (Q i))

theorem unweighted (u : Flat.Queries (home m) A α Q) : Offers A α 0 Q := by
  refine ⟨u.whole,?_⟩
  intro d g h
  obtain ⟨i,l⟩ := (u.exact g).mp ⟨_,subset_univ _,whole d,h⟩
  exact ⟨i,l,by simp [Compress.score]⟩

abbrev Ask (m n : ℕ) (K : Type) := PairTable m K → (Labels m → K) → (Fin m → ℕ) →
  Pulse (Fin n → Finset (Labels m))

structure Valid (p : Ask m n K) (N c : ℕ) (permit : (Fin m → ℕ) → Prop) : Prop where
  call : ∀ {A : PairTable m K}, Legal A → ∀ α w, permit w → (∀ i, w i ≤ N) →
    (p A α w).Ensures (Offers A α w) c

def zero (m : ℕ) := fun w : Fin m → ℕ => w = 0
def all (m : ℕ) := fun _ : Fin m → ℕ => True

def parent (i : Labels m) :=
  Pulse.view i (fun j => ref (inl j : Labels m)) (fun j => ref (inl j : Labels m))

def plain (a : Axis (Labels m)) := tab a parent

theorem plain_val (a : Axis (Labels m)) : (plain a).val = home m := by
  ext (i|i) <;> rfl

theorem plain_time (a : Axis (Labels m)) : (plain a).time ≤ 4+a.len*8 :=
  tab_le _ (n:=4) (fun i => by rcases i with i|i <;> exact le_rfl)

def light [DecidableEq K] (p : Strip.Rig (Fin n) (Labels m)) : Ask m n K :=
  fun A α _ => do
    let h ← plain p.u
    Flat.query p h A α

theorem light_ok [DecidableEq K] {p : Strip.Rig (Fin n) (Labels m)}
    (v : p.Good) (q : p.n ≤ p.k) (t : p.k ≤ k) (u : 0 < k) :
    Valid (light (K:=K) p) N (Flat.factor p.l*k^2+5+p.u.len*8) (zero m) := by
  constructor
  intro A a α w e _
  change w = 0 at e
  subst w
  obtain ⟨b,r⟩ := Flat.query_ok v (clean a) q t u α
  simp only [light,Pulse.Ensures,bind_val,bind_time,plain_val]
  exact ⟨unweighted b,by have := plain_time p.u;omega⟩

end Oracle

end
end FastLDMI.TS2
