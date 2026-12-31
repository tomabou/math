import Rank2.Internal.Recover

/-! Translate an obstruction in the normalized table to a concrete
nonzero transfer in the input coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Board
open Pencil Transfer Surface BoolMM
open Bundle (Covers)

abbrev Request (d m : ℕ) := Both (Cut.Raw d m) (Body d m)
abbrev Tagged (d m : ℕ) := Both (Request d m) (Panel.Receipt m)
abbrev Recovery (d m : ℕ) := Both (Request d m) (Signal m)

variable {m d w h b j L : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A C : Mid m K} {z : Fin d → K} {c u : Fin m → K}
    {k : Fin m} {s : Slots m} {a : Left m K} {e : Right m K} {p : K}
    {E : Kit d m L} {F : Fee} {hL : 0 < L}

def request (z : Fin d → K) (a : Left m K) (C : Mid m K) (e : Right m K)
    (k : Fin m) (c : Fin m → K) (A : Mid m K) : Request d m K :=
  ((z,a,C,e),body z k c A C)

structure Assembled (g : Gauge K) (b : ℕ) (z : Fin d → K)
    (a : Left m K) (C : Mid m K) (e : Right m K)
    (k : Fin m) (c : Fin m → K) (A : Mid m K) : Prop extends Fit g b z k c A C where
  smallL : Small g b a
  smallR : Small g b e
  portal : ∃ p, Portal a C e k c A p
  accept : Accepted A k → Vanishes a C e (Support.all m) 0

def sites (k : Fin m) (s : Slots m) : Fin 5 → Fin m := ![k,s 0,s 1,s 2,s 3]

def localSites (m d : ℕ) : Fin 5 → SiteAddr (Recovery d m) m :=
  let S : Code (Recovery d m) (Spots m) := .seq .snd .snd
  let V : Code (Recovery d m) (Panel.Data d m) := .seq (.seq .fst .snd) .fst
  ![Panel.anchor V,S.atIdx 0,S.atIdx 1,S.atIdx 2,S.atIdx 3]

theorem covers (k : Fin m) (s : Slots m) :
    Covers (sites k s) (Cut.included (insert k (Set.range s))) := by
  intro i
  rw [Cut.mem_included]
  constructor
  · rintro (rfl|⟨j,rfl⟩)
    · exact ⟨0,rfl⟩
    · fin_cases j
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
  · rintro ⟨j,rfl⟩
    fin_cases j
    · exact .inl rfl
    · exact .inr ⟨0,rfl⟩
    · exact .inr ⟨1,rfl⟩
    · exact .inr ⟨2,rfl⟩
    · exact .inr ⟨3,rfl⟩

def translate (E : Kit d m L) (hd : 6 ≤ d) : Code (Recovery d m) (Point m) :=
  Short.recover E (.seq (.seq .fst .fst) .snd) (.seq .snd .fst) (localSites m d)
    (.seq (.seq .fst .fst) .fst) hd

namespace Assembled
variable (ha : Assembled g b z a C e k c A)
include ha

omit [DecidableEq K] in
theorem low : Low g b (Request d m) (request z a C e k c A) :=
  ⟨⟨ha.alphabet.2,ha.smallL,ha.smallC,ha.smallR⟩,ha.toFit.low⟩

theorem translate_ok (he : E.Valid F) (hd : 6 ≤ d)
    (ha' : Alarm A C c k (u,s)) (hb : b ≤ h) (hu : Stage.Bounded g h u) :
    Yields g (translate E hd) (request z a C e k c A,u,s) (Witness a C e)
      (Short.recoverW m 5 F) (Short.recoverH h 5 F) := by
  obtain ⟨S,R,hs,hr,hy⟩ := ha'
  have hp := Peek.fst (A := Request d m) (B := Signal m)
    g (request z a C e k c A) (u,s)
  have hq := Peek.snd (A := Request d m) (B := Signal m)
    g (request z a C e k c A) (u,s)
  have hx := hq.right.cost (h := 0) (fun _ => trivial)
  have ht : Addresses g (localSites m d) (request z a C e k c A,u,s) (sites k s) := by
    intro i
    fin_cases i
    · exact (hp.right.left.right.right.left.cost (h := 0) trivial).weaken (by decide) le_rfl
    · exact (hx.get 0).weaken (by decide) le_rfl
    · exact (hx.get 1).weaken (by decide) le_rfl
    · exact (hx.get 2).weaken (by decide) le_rfl
    · exact (hx.get 3).weaken (by decide) le_rfl
  have hl := ha.low.mono hb
  refine Short.recover_ok he hr (hq.left.cost (h := h) hu) (hp.left.right.cost hl.1.2)
    ht (hp.left.left.cost hl.1.1) hd ha.alphabet.1 (ha.bound.trans hb) (covers k s) ?_
  intro ho hz
  obtain ⟨p,hw⟩ := ha.portal
  have hk : k ∉ Set.range s := by rintro ⟨i,hx⟩; exact hy.1 i hx
  exact hy.2 (hw.solid (ha.toFit.rich he).many hr hs ho hk hz)

end Assembled
end Rank2.Internal.Star.Board
