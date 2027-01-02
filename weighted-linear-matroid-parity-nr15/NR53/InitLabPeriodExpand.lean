import NR53.InitLabPeriodTickets
import NR53.BookPromote
import NR53.GrebeEmpty

/-! Original pair labels are included as the initial segment of the enlarged label set. Explicit truncation of the returned mask prevents garbage bits in the added segment. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Phys.Bands.Level Tables
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F} {w v : ℤ}
variable {A : Tagged F (Fin n) (Fin m)} {Q : Fin n → Tagged F (Fin n) (Fin m)}
  {a : Partition n}

open Recovery Substitute Substitute.Pool
variable {v₀ : Mem F} {o : Labels.Return F}

def embedId (m n : ℕ) : Fin m ↪ Fin (m+n) :=
  ⟨fun i => i.castAdd n,fun _ _ h => Fin.ext (congrArg (fun j : Fin (m+n) => j.val) h)⟩

def extendIds (A : Tagged F (Fin n) (Fin m)) : Tagged F (Fin n) (Fin (m+n)) :=
  fun K w b x y => ∃ J, J.map (embedId m n) = K ∧ A J w b x y

theorem extend_forget (A : Tagged F (Fin n) (Fin m)) :
    Recover.forget (extendIds A) = Recover.forget A := by
  funext w b x y
  apply propext
  exact ⟨fun ⟨_,J,_,a⟩ => ⟨J,a⟩,fun ⟨J,a⟩ => ⟨_,J,rfl,a⟩⟩

theorem extend_holds (T : Keys n (m+n))
    (a : A ∅ 0 0 1 1) (u : UnitAtEmpty A)
    (t : Recover.Priced A {i | T.owner (i.castAdd n) ∈ L} (fun i => T.fee (i.castAdd n))) :
    T.Holds L (extendIds A) := by
  refine ⟨⟨∅,map_empty _,a⟩,?_,?_⟩
  · rintro w b x y ⟨J,e,h⟩
    have g : J = ∅ := by simpa using e
    exact u (g ▸ h)
  rintro J w b x y ⟨K,rfl,h⟩
  obtain ⟨l,r⟩ := t h
  rw [sum_map]
  refine ⟨?_,r⟩
  intro i d
  obtain ⟨j,s,rfl⟩ := mem_map.mp d
  exact l s

def truncateIds (m : ℕ) (o : Labels.Return F) : Labels.Return F :=
  (o.1,o.2.1,tab false m o.2.2)

theorem truncated (m n : ℕ) (u : IDs) :
    (Pool.chosen m u).map (embedId m n) = Pool.chosen (m+n) (tab false m u) := by
  ext i
  rw [mem_map,chosen_iff]
  constructor
  · rintro ⟨k,h,rfl⟩
    change tab false m u k.val = true
    rwa [tab_in _ _ k.isLt,← chosen_iff (i:=k)]
  intro h
  by_cases e : i.val < m
  · exact ⟨⟨_,e⟩,chosen_iff.mpr ((tab_in _ _ e).symm.trans h),Fin.ext rfl⟩
  simp [tab,e] at h

theorem extend_response (h : Recovery.Book.responseTo A j v₀ o) :
    Recovery.Book.responseTo (extendIds A) j v₀ (truncateIds m o) := by
  obtain ⟨⟨w,b,x,c,d,r⟩,e,s⟩ := h
  exact ⟨⟨w,b,x,c,d,_,truncated m n _,r⟩,e,s⟩

theorem pay_truncate (k : I → ℕ) (f : I → Labels.Return F) (b : Budget T)
    (h : ∀ i, (k i:ℝ) ≤ T i) :
    Paid F (fun i => (k i,f i)) (fun i => truncateIds (k i) (f i)) T := by
  have a := Fixed.var (F:=F) (X:=ℕ × Labels.Return F)
  have u := Fixed.var (F:=F) (X:=(ℕ × Labels.Return F) × ℕ)
  have v := a.fst.payTab (.bit false) (u.fst.snd.snd.snd.get u.snd)
    (fun i => (k i,f i)) b h
  exact Paid.input.snd.fst.pair (Paid.input.snd.snd.fst.pair v)

end NR53.Branched.Rescan.Period
