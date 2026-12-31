import Rank2.Prime.WeightTriple

/-! One high-degree pivot round. All representatives are found by explicit linear searches. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w : ℕ}
    {A B : Wire} {x : A K} {W : Cells m K}
namespace Weight
open Atomic
variable {i j k v : Fin m} {p : Fin m → Fin m} {z : Fin d → K}
open Rank2.Internal.Star.Scout
open BoolMM
variable {r : Rule} {q : Gate} {L : Library d m} {B₀ : Polynomial ℕ}

abbrev Dials (m : ℕ) := (Bool × Bool) × Fin m × Fin m

def one (d : ℕ) (u : Dials m) : SelectV (Slate d m) m := .addr u.2.1
def two (d : ℕ) (u : Dials m) : SelectV (Slate d m) m :=
  if u.1.1 then pivot d m else if u.1.2 then .addr u.2.2 else .atIdx (rep d m) u.2.2
def three (d : ℕ) (u : Dials m) : SelectV (Slate d m) m :=
  if u.1.1 then .addr u.2.2 else if u.1.2 then pivot d m else .addr u.2.2

def stage (o : Fin m) (L : Library d m) (r : Rule) :=
  sweep (cells d m) (one d) (two d) (three d) r (scan o L r)

def stageW (m w : ℕ) := sweepW (4*(m*m)) (scanW m w)
def stageH (m h : ℕ) (P : Polynomial ℕ) := sweepH h (scanH m h P)

theorem stage_ok (h₀ : Small g h z W) (hw : Standard W) (hs : Straight W)
    (hr : r.Assumes W) (hp : Represents W v p) (o : Fin m) (hl : Correct L w B₀) :
    Yields g (stage o L r) (slate z W v p) (Report r W (Covers r W v))
      (stageW m w) (stageH m h B₀) := by
  have he : Fintype.card (Dials m) = 4*(m*m) := by simp [Dials]
  rw [stage,stageW,←he]
  apply sweep_ok (h₀.low v p) (by simp [frame,cells,cap]) rfl
  · intro i; simp [one,cap,frame]
  · rintro ⟨⟨u,t⟩,a,b⟩
    cases u <;> cases t <;> simp [two,pivot,rep,Code.atIdx,cap,frame]
  · rintro ⟨⟨u,t⟩,a,b⟩
    cases u <;> cases t <;> simp [three,pivot,cap,frame]
  intro hn
  apply scan_ok h₀ _ o hl
  exact ⟨hw,hs,hr,hp,fun i k => ⟨hn ((true,true),i,k),hn ((false,true),i,k)⟩,
    fun i k => hn ((false,false),i,k)⟩

abbrev GroupW (d m : ℕ) := Both (WeightInput d m) (AddrV m)

def commonF (d : ℕ) (k i : Fin m) : Code (GroupW d m) Flag :=
  let Y : Code (GroupW d m) (TableW m) := Code.seq .fst .snd
  both (edge Y (.addr i) .snd) (edge Y (.addr i) (.addr k))

def chooseOne (d : ℕ) (o k : Fin m) : Code (GroupW d m) (AddrV m) :=
  Frag.seek (commonF d k) Code.addr (.addr o)

def chooseAll (d : ℕ) (o : Fin m) : Code (GroupW d m) (Track m) :=
  .tab (chooseOne d o)

def allW (m : ℕ) := m*(m*(tariff+1)+1+2)

theorem pick_ok (h₀ : Small g h z W) (o v k : Fin m) :
    Yields g (chooseOne d o k) ((z,W),v)
      (fun a => ∀ i, Edge W i v → Edge W i k → Edge W a v ∧ Edge W a k)
      (m*(tariff+1)+1) (roof tariff h) := by
  have ht (i : Fin m) : Tests g (commonF d k i) ((z,W),v)
      (Edge W i v ∧ Edge W i k) tariff (roof tariff h) := by
    refine test (show Low g h (GroupW d m) ((z,W),v) from
      ⟨⟨h₀.alphabet.2,h₀.data⟩,trivial⟩) ?_ ?_
    · simp [commonF,edge,getH,box,Code.get,Code.atIdx,both,opposite,cap,tariff]
    rw [commonF,val_both,edge_iff,edge_iff]; rfl
  rw [show m*(tariff+1)+1 = Fintype.card (Fin m)*(tariff+1)+1 by simp]
  apply Yields.seek ht
  · intro i hi
    exact ⟨_,(Cost.addr ..).weaken le_rfl (Nat.zero_le _),fun _ _ _ => hi⟩
  intro hn
  exact ⟨_,(Cost.addr ..).weaken le_rfl (Nat.zero_le _),fun i hi hk => (hn i ⟨hi,hk⟩).elim⟩

theorem all_ok (h₀ : Small g h z W) (o v : Fin m) :
    Yields g (chooseAll d o) ((z,W),v) (Represents W v) (allW m) (roof tariff h) := by
  obtain ⟨p,hp,he⟩ := Yields.tab (pick_ok h₀ o v)
  rw [Fintype.card_fin] at hp
  exact ⟨p,hp,fun i k => he k i⟩

def attach (d m : ℕ) : Code (Both (GroupW d m) (Track m)) (Slate d m) :=
  .pair (.seq .fst .fst) (.pair (.seq .fst .snd) .snd)

def round (o : Fin m) (L : Library d m) (r : Rule) : Code (GroupW d m) (Result m) :=
  .keep (chooseAll d o) (.seq (attach d m) (stage o L r))

def roundW (m w : ℕ) := allW m + (7 + stageW m w)
def roundH (m h : ℕ) (P : Polynomial ℕ) :=
  max (roof tariff h) (max (roof 7 h) (stageH m h P))

theorem round_ok (h₀ : Small g h z W) (hw : Standard W) (hs : Straight W)
    (hr : r.Assumes W) (o v : Fin m) (hl : Correct L w B₀) :
    Yields g (round o L r) ((z,W),v) (Report r W (Covers r W v))
      (roundW m w) (roundH m h B₀) := by
  obtain ⟨p,hp,he⟩ := all_ok h₀ o v
  have hx : Low g h (Both (GroupW d m) (Track m)) (((z,W),v),p) :=
    ⟨⟨⟨h₀.alphabet.2,h₀.data⟩,trivial⟩,fun _ => trivial⟩
  have ha : Cost g (attach d m) (((z,W),v),p) (slate z W v p) 7 (roof 7 h) :=
    Atomic.cost (p := attach d m) hx (by simp [attach,cap]) rfl
  exact Yields.keep hp (Yields.seq ha (stage_ok h₀ hw hs hr he o hl))

end Weight

end Rank2.Prime
