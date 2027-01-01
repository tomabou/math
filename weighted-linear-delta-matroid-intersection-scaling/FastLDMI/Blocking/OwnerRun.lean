import FastLDMI.Blocking.StockRun
import FastLDMI.Blocking.PricesRun
import FastLDMI.Blocking.ProperRun

/-! Identify the split pair, the active block mask and its list. -/

namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}


open MM Emit

variable {w : ℕ} {axis : Axis (V T I R)} {L : List (Marked (V T I R))}
    {z : Stamp (V T I R)}

variable {B : Stock T I R K} {u : Family T I R K} {rr : Axis R} {j₀ : R}

def splitFlag (H : Finset (V T I R)) (j : R) :=
  let a := tip (T:=T) (I:=I) j
  let b := bud (T:=T) (I:=I) j
  (⟨decide (a ∈ H) && !decide (b ∈ H),2+2+2+2+2+2+1+1+1+1⟩ : Result Bool)

def owner (rr : Axis R) (j₀ : R) (H : Finset (V T I R)) : Result R :=
  let v := scan rr (splitFlag H)
  match v.value with
  | [] => ⟨j₀,2+v.cost+2+1⟩
  | j::_ => ⟨j,2+v.cost+2+1⟩

theorem owner_spec (rr : Axis R) (j₀ : R) (h : ExistsCut F H)
    (p : ∀ e ∈ F.cuts, ProperCut F.used e.1) :
    splits H (owner rr j₀ H).value ∧ (owner rr j₀ H).cost ≤ 11+26*rr.len := by
  obtain ⟨x,_,k⟩ := scan_le (n:=16) rr (splitFlag H) (fun _ => le_rfl)
  have iff (j) : j ∈ (scan rr (splitFlag H)).value ↔ splits H j := by
    simp [x,splitFlag,splits]
  dsimp only [owner]
  cases w : (scan rr (splitFlag H)).value with
  | nil =>
    obtain ⟨j,_,m⟩ := h.branch p
    have := (iff j).mpr m
    rw [w] at this
    contradiction
  | cons j L =>
    exact ⟨(iff _).mp (w.symm ▸ List.mem_cons_self),by simp only; omega⟩

def keepFlag (U : Finset R) (H : Finset (V T I R)) (t : V T I R → Bool)
    (i : V T I R) : Result Bool :=
  match i with
  | .inr (.inr (.inl _)) =>
    ⟨decide (i ∈ H) && t i,2+1+2+1+2+1+1+1+1⟩
  | .inr (.inr (.inr j)) =>
    ⟨(decide (i ∈ H) && decide (j ∈ U)) && t i,2+1+2+1+2+1+1+1+1+1+1⟩
  | _ => ⟨false,2+1+2+1+1⟩

theorem keep_le (U : Finset R) (H : Finset (V T I R)) (t : V T I R → Bool)
    (i : V T I R) :
    (keepFlag U H t i).cost ≤ 14 := by
  rcases i with _|(_|(_|_)) <;> exact of_decide_eq_true rfl

variable [Fintype T] [Fintype I] [Fintype R]

def blockList (axis : Axis (V T I R)) (U : Finset R) (H : Finset (V T I R))
    (t : V T I R → Bool) :=
  let y := fill axis false (keepFlag U H t)
  let b := scan axis (fun i => ⟨y.value i,1⟩)
  (⟨(bits y.value,b.value),6+y.cost+2+b.cost+2⟩ :
    Result (Finset (V T I R) × List (V T I R)))

variable [Field K]

omit [Field K] [Fintype T] [Fintype R] in
theorem keep_spec (F : Frozen T I R K) (H : Finset (V T I R))
    (P : Finset (Finset (V T I R))) (i : V T I R) :
    (keepFlag F.used H (watching P) i).value = true ↔ i ∈ blocks F P H := by
  rcases i with _|(_|(_|_))
  · simp [keepFlag,blocks_mem,Right]
  · simp [keepFlag,blocks_mem,Right]
  · change _ ↔ snd _ ∈ _
    rw [blocks_real]
    simp only [snd,keepFlag,Bool.and_eq_true,decide_eq_true_eq,watch_true]
  change _ ↔ tip _ ∈ _
  rw [blocks_tip]
  simp only [tip,keepFlag,Bool.and_eq_true,decide_eq_true_eq,watch_true,and_assoc]

omit [Field K] in
theorem block_spec (axis : Axis (V T I R)) (F : Frozen T I R K) (H : Finset (V T I R))
    (P : Finset (Finset (V T I R))) :
    let z := blockList axis F.used H (watching P)
    z.value.1 = blocks F P H ∧
    (∀ i, i ∈ z.value.2 ↔ i ∈ blocks F P H) ∧ z.value.2.Nodup ∧
    z.cost ≤ 24+32*axis.len := by
  let f := keepFlag F.used H (watching P)
  let u := fun i => (f i).value
  obtain ⟨x,c⟩ := fill_spec axis false f u (fun _ => rfl) (fun i => keep_le F.used H (watching P) i)
  obtain ⟨y,b,k⟩ := scan_le (n:=1) axis (fun i => ⟨u i,1⟩) (fun _ => le_rfl)
  unfold f at c x
  simp only [blockList,x]
  refine ⟨?_,fun i => (y i).trans (keep_spec F H P i),b,?_⟩
  · ext i
    exact (bits_mem _ _).trans (keep_spec F H P i)
  omega

end
end FastLDMI.Blocking.Regions
