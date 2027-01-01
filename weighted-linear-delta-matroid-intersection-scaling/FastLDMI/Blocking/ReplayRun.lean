import FastLDMI.Blocking.ReplayRead

/-! The two passes of replay. A fresh marker starts as one flat trie.
Concatenation charges all emitted indices. -/
namespace FastLDMI.Blocking.Replay
open LDMI Layers MM Sparse Emit
open Sparse.Step (fee)
variable {V I : Type} {n : ℕ}
    {tag : Fin n → Option (V × ℕ)} {out : Fin n → Option (Fin n)}
    {items : Fin n → List I}


def flagRun : List (Fin n) → Result (Fin n → Bool)
  | [] => ⟨fun _ => false,2+1+2⟩
  | i::L =>
    let r := flagRun L
    let a := edit r.value i true
    ⟨a.value,2+2+1+r.cost+1+3+a.cost⟩

theorem flag_spec (L : List (Fin n)) :
    (flagRun L).value = flag L.toFinset ∧
    (flagRun L).cost ≤ 5+2*L.length*fee n := by
  induction L with
  | nil => exact ⟨by funext x; simp [flag,flagRun],by simp [flagRun]⟩
  | cons i L ih =>
    obtain ⟨a,b⟩ := ih
    constructor
    · funext j
      by_cases t : i = j
      · subst j; simp [flagRun,edit,flag]
      simp [flagRun,edit,a,flag,Ne.symm t]
    have e := edit_le (flagRun L).value i true
    have p := fee_ge n
    simp only [flagRun,List.length_cons,mul_add,add_mul,mul_one]
    unfold Step.fee Core.fee at p ⊢ b
    omega

def finalRun (tag : Fin n → Option (V × ℕ)) (out : Fin n → Option (Fin n))
    (mark : Fin n → Bool) (i : Fin n) : Result Bool :=
  match tag i with
  | none => ⟨false,1+2+1⟩
  | some _ => match out i with
    | none => ⟨true,1+2+1+2+1⟩
    | some j =>
      let r := lookup mark j
      ⟨!r.value,1+2+1+2+1+2+r.cost+1⟩

theorem final_spec (tag : Fin n → Option (V × ℕ)) (out : Fin n → Option (Fin n))
    (mark : Fin n → Bool) (i : Fin n) :
    (finalRun tag out mark i).value = tail tag out mark i ∧
    (finalRun tag out mark i).cost ≤ 2*fee n := by
  have p := fee_ge n
  unfold finalRun tail
  cases tag i with
  | none => exact ⟨rfl,by simp only; omega⟩
  | some _ =>
    cases out i with
    | none => exact ⟨rfl,by simp only; omega⟩
    | some j =>
      have := lookup_le mark j
      have := price_le n
      refine ⟨rfl,?_⟩
      simp only [Step.fee,Core.fee]
      omega

def collect (tag : Fin n → Option (V × ℕ)) (out : Fin n → Option (Fin n))
    (items : Fin n → List I) (L : List (Fin n)) : Result (List I) :=
  let f := flagRun L
  let y := Seq.select (finalRun tag out f.value) L
  let z := Seq.stitch (fun i => ⟨items i,1⟩) y.value
  ⟨z.value,1+f.cost+4+y.cost+2+z.cost⟩

theorem collect_spec (tag : Fin n → Option (V × ℕ)) (out : Fin n → Option (Fin n))
    (items : Fin n → List I) (L : List (Fin n)) :
    let r := collect tag out items L
    r.value = recover tag out items L ∧
    r.cost ≤ 5*(1+L.length)*fee n + 8*(recover tag out items L).length := by
  obtain ⟨a,b⟩ := flag_spec L
  let v := flag L.toFinset
  obtain ⟨y,z⟩ := Seq.select_le (finalRun tag out v) L _ (fun i => (final_spec tag out v i).1)
    (fun i => (final_spec tag out v i).2)
  obtain ⟨e,c⟩ := Seq.stitch_le (T:=1) (fun i => ⟨items i,1⟩)
    (L.filter (tail tag out v)) items (fun _ => rfl) (fun _ => le_rfl)
  have h := List.length_filter_le (tail tag out v) L
  have p := fee_ge n
  have t := Nat.mul_le_mul_left L.length p
  unfold v at y z e c h
  simp only [collect,a,y,e,recover]
  refine ⟨trivial,?_⟩
  nlinarith

def pairs (m : Fin n → Fin n) (L : List (Fin n)) :=
  Seq.stitch (fun i => ⟨[i,m i],1+1+3+3⟩) L

theorem pairs_spec (m : Fin n → Fin n) (L : List (Fin n)) :
    (pairs m L).value = list m L ∧ (pairs m L).cost ≤ 3+35*L.length := by
  obtain ⟨e,c⟩ := Seq.stitch_le (T:=8) (fun i => ⟨[i,m i],1+1+3+3⟩)
    L (fun i => [i,m i]) (fun _ => rfl) (fun _ => le_rfl)
  change _ ≤ _ + 8*(list m L).length at c
  rw [(lists ..).2] at c
  exact ⟨e,c.trans (by omega)⟩

def readTrack (m : Fin n → Fin n) (p : Track (Fin n)) :=
  let u := pairs m p.1
  let v := pairs m p.2
  let w := Seq.join v.value u.value
  (⟨w.value,1+2+u.cost+1+2+v.cost+2+w.cost⟩ : Result (List (Fin n)))

theorem read_spec (m : Fin n → Fin n) (p : Track (Fin n)) :
    (readTrack m p).value = rewind m p ∧
    (readTrack m p).cost ≤ 17+51*(p.1.length+p.2.length) := by
  obtain ⟨u,c⟩ := pairs_spec m p.1
  obtain ⟨v,d⟩ := pairs_spec m p.2
  simp only [readTrack,u,v,Seq.join_eq,(lists ..).2]
  exact ⟨rfl,by omega⟩

def replay (m : Fin n → Fin n) (tag : Fin n → Option (V × ℕ)) (out : Fin n → Option (Fin n))
    (items : Fin n → List I) (p : Track (Fin n)) : Result (List I) :=
  let L := readTrack m p
  let r := collect tag out items L.value
  ⟨r.value,2+L.cost+4+r.cost⟩

theorem replay_spec (m : Fin n → Fin n) (tag : Fin n → Option (V × ℕ))
    (out : Fin n → Option (Fin n)) (items : Fin n → List I) (p : Track (Fin n)) :
    let r := replay m tag out items p
    let L := recover tag out items (rewind m p)
    r.value = L ∧ r.cost ≤ 12*(1+p.1.length+p.2.length)*fee n + 8*L.length := by
  obtain ⟨u,c⟩ := read_spec m p
  obtain ⟨v,d⟩ := collect_spec tag out items (rewind m p)
  rw [(rewind_spec ..).2] at d
  have := fee_ge n
  simp only [replay,u]
  exact ⟨v,by nlinarith⟩
end FastLDMI.Blocking.Replay
