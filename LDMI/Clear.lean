import LDMI.External

/-! Simultaneous row and column clearing in both directions. Every
nonzero coefficient is justified by the same dual distance estimate. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {x y i j k h b w : V} {X T : Finset V} {A : Mat V K}
set_option linter.unusedSectionVars false

def elimCoeff (A : Mat V K) (w y : V) (T : Finset V) (i : V) :=
  if i ∈ T then -A w i / A w y else 0

def State.clearRow (r : State V K W) (w y : V) (T : Finset V) :=
  r.mix y (elimCoeff r.A w y T)

def State.outRow (r : State V K W) (f : Frame V) (b : V) :=
  r.clearRow (f.mate b) b ((univ \ r.d.inside b).erase b)

def State.inRow (r : State V K W) (f : Frame V) (b : V) :=
  r.clearRow b (f.mate b) ((r.d.inside b).erase (f.mate b))

theorem elim_active (g : elimCoeff A w y T i ≠ 0) : i ∈ T ∧ Edge A w i := by
  by_cases h : i ∈ T
  · exact ⟨h,fun e => g (by simp [elimCoeff,e])⟩
  · exact False.elim (g (if_neg h))

theorem clear_zero (e : Edge r.A w y) (nw : w ∉ T) (hi : i ∈ T) :
    (r.clearRow w y T).A w i = 0 := by
  unfold Edge at e
  simp [State.clearRow,State.mix,shear,elimCoeff,nw,hi,e]

theorem clear_fixed (p : r.A i y = 0) (q : i ∉ T ∨ r.A w i = 0) (j : V) :
    (r.clearRow w y T).A i j = r.A i j := by
  rcases q with q|q <;> simp [State.clearRow,State.mix,shear,elimCoeff,p,q]

structure TipClean (I : Problem V K W) (r : State V K W) (b : V) : Prop where
  edge : Edge r.A b (I.f.mate b)
  zero : ∀ i ∈ r.live I.f, i ∉ r.d.inside b → i ≠ b → r.A (I.f.mate b) i = 0

def BudClean (I : Problem V K W) (r : State V K W) (b : V) :=
  ∀ i ∈ r.d.inside b, i ≠ I.f.mate b → r.A b i = 0

namespace Raw
variable (a : Raw I r)
include a

theorem tip_live (hk : k ∈ r.d.cuts) : I.f.mate k ∈ r.live I.f := a.body hk (a.lam.tip hk)

theorem tip_nbud (hk : k ∈ r.d.cuts) (hb : b ∈ r.d.cuts) : I.f.mate k ≠ b :=
  fun e => a.lam.ok.tag (a.lam.bank hk) (e.symm ▸ a.lam.bank hb)

theorem out_mix (hb : b ∈ r.d.cuts) :
    Mix I r b (elimCoeff r.A (I.f.mate b) b ((univ \ r.d.inside b).erase b)) := by
  refine ⟨a,I.f.aux_bud hb,by simp [elimCoeff],?_⟩
  intro i hi n
  obtain ⟨m,e⟩ := elim_active n
  have h := (mem_sdiff.mp (mem_erase.mp m).2).2
  have q := a.valid.edge _ hi _ (a.tip_live hb) (a.alt.flip e)
  rw [a.lam.outer_tip hb h] at q
  linarith only [q,a.bal.bud b hb]

theorem out_clean (hb : b ∈ r.d.cuts) (e : Edge r.A b (I.f.mate b)) :
    TipClean I (r.outRow I.f b) b := by
  constructor
  · change Edge (shear _ _ _) _ _
    rw [Edge,shear_row a.alt (a.out_mix hb).fix]
    exact e
  · intro i _ h n
    exact clear_zero (a.alt.flip e)
      (by simp [a.lam.tip hb]) (mem_erase.mpr ⟨n,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩)

theorem in_mix (hb : b ∈ r.d.cuts) :
    Mix I r (I.f.mate b) (elimCoeff r.A b (I.f.mate b) ((r.d.inside b).erase (I.f.mate b))) := by
  refine ⟨a,I.f.aux_tip hb,by simp [elimCoeff],?_⟩
  intro i hi n
  obtain ⟨m,e⟩ := elim_active n
  have q := a.valid.edge _ (a.bud_live hb) _ hi e
  rw [a.lam.tip_path hb (mem_erase.mp m).2,r.d.symm (I.f.mate b)] at q
  linarith only [q,a.bal.bud b hb]

theorem in_clean (hb : b ∈ r.d.cuts) (e : TipClean I r b) :
    BudClean I (r.inRow I.f b) b := by
  intro i hi n
  exact clear_zero e.edge (fun h => a.lam.out _ hb (mem_erase.mp h).2) (mem_erase.mpr ⟨n,hi⟩)

theorem in_off (_hb : b ∈ r.d.cuts) (e : TipClean I r b)
    (hi : i ∈ r.live I.f) (out : i ∉ r.d.inside b) (n : i ≠ b) (j : V) :
    (r.inRow I.f b).A i j = r.A i j := by
  exact clear_fixed (a.alt.rev (e.zero _ hi out n)) (Or.inl fun t => out (mem_erase.mp t).2) _

end Raw
end LDMI
