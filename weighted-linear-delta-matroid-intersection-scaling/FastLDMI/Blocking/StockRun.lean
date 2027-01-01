import FastLDMI.Blocking.Cards
import FastLDMI.Blocking.ArrayRun

/-! The mutable frontier. There are three dense arrays, storing
active bits, lists of actual messages, and the precomputed maximum
size in each list. Only the recipient's peak is recomputed. -/

namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}


open MM Emit

variable {w : ℕ} {axis : Axis (V T I R)} {B : Stock T I R K}
    {D' : Packet T I R K}

structure Roster (T I R K : Type) where
  watch : V T I R → Bool
  packet : V T I R → Packet T I R K
  maxSize : V T I R → ℕ

def watching (P : Finset (Finset (V T I R))) (x : V T I R) := by
  classical exact decide (Awake P x)

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem watch_true : watching P x = true ↔ Awake P x := by
  classical simp [watching]

def maxRun : Packet T I R K → Result ℕ
  | [] => ⟨0,2+1⟩
  | i::L =>
    let y := maxRun L
    ⟨max i.1 y.value,2+2+1+y.cost+1+1+1+1⟩

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem maxRun_eq (v : Packet T I R K) :
    maxRun v = ⟨peak v,3+9*v.length⟩ := by
  induction v with
  | nil => rfl
  | cons i L ih =>
    simp only [peak,maxRun,ih,Result.mk.injEq,List.length_cons]
    exact ⟨trivial,by omega⟩

def retire (t : V T I R → Bool) (H : Finset (V T I R)) (i : V T I R) :=
  let y : Result (V T I R) := match i with
    | .inr (.inr (.inr j)) => ⟨bud j,2+1+2+1+2+1+2+2+2⟩
    | _ => ⟨i,2+1+2+1+2+1⟩
  (⟨t i && !decide (y.value ∈ H),y.cost+1+1+1+1⟩ : Result Bool)

theorem retire_spec (P : Finset (Finset (V T I R))) (H : Finset (V T I R)) (i : V T I R) :
    (retire (watching P) H i).value = watching (insert H P) i ∧
    (retire (watching P) H i).cost ≤ 19 := by
  constructor
  · rw [Bool.eq_iff_iff,watch_true,awake_insert,← watch_true]
    rcases i with _|(_|(_|_)) <;> simp [retire,guardOf,and_comm]
  rcases i with _|(_|(_|_)) <;> exact of_decide_eq_true rfl

def transfer (axis : Axis (V T I R)) (s : Roster T I R K)
    (H : Finset (V T I R)) (x : V T I R) (v : Packet T I R K) :=
  let a := fill axis false (retire s.watch H)
  let b := maxRun v
  let r := Function.update s.packet x v
  let w := Function.update s.maxSize x b.value
  (⟨⟨a.value,r,w⟩,1+5+a.cost+1+b.cost+2+2+3⟩ : Result (Roster T I R K))

variable [Field K]

def roster (d : ℕ) (P : Finset (Finset (V T I R))) (B : Stock T I R K) : Roster T I R K :=
  ⟨watching P,packets d B,width d B⟩

def beginPacket (K : Type) [Field K] (d : ℕ) (x : V T I R) : Result (Packet T I R K) :=
  match x with
  | .inr (.inr (.inl i)) =>
    if d = 0 then ⟨[],2+1+2+1+2+1+1+1⟩
    else ⟨[(1,Word.single x 1,[i])],2+1+2+1+2+1+1+1+1+1+1+2+2+2+2+1+3+2+2+1+3⟩
  | _ => ⟨[],2+1+2+1+2+1+1⟩

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem begin_eq (d : ℕ) (x : V T I R) :
    let v := beginPacket K d x
    v.value = packets d (fun _ => []) x ∧ v.cost ≤ 36 ∧ v.value.length ≤ 1 := by
  rcases x with _|(_|(_|_)) <;> by_cases h : d = 0 <;>
    simp [beginPacket,packets,direct,h,snd]

def opening (K : Type) [Field K] (axis : Axis (V T I R)) (d : ℕ) :=
  let a := fill axis false (fun _ => ⟨true,1⟩)
  let r := fill axis [] (beginPacket K d)
  let w := fill axis 0 (fun i =>
    let q := maxRun (r.value i)
    ⟨q.value,1+1+q.cost⟩)
  (⟨⟨a.value,r.value,w.value⟩,3+a.cost+4+r.cost+3+w.cost+3⟩ : Result (Roster T I R K))

theorem opening_spec (K : Type) [Field K] (axis : Axis (V T I R)) (d : ℕ) :
    let v := opening K axis d
    v.value = roster d ∅ (fun _ => []) ∧ v.cost ≤ 40+75*axis.len := by
  obtain ⟨x,c⟩ := fill_spec (n:=1) axis false (fun _ => ⟨true,1⟩)
    (watching ∅) (fun _ => by symm; rw [watch_true]; simp [Awake,ClearAt]) (fun _ => le_rfl)
  let B : Stock T I R K := fun _ => []
  obtain ⟨r,z⟩ := fill_spec axis [] (beginPacket K d) (packets d B)
    (fun i => (begin_eq (K:=K) d i).1) (fun i => (begin_eq (K:=K) d i).2.1)
  let g := fun i =>
    let q := maxRun (packets d B i)
    (⟨q.value,1+1+q.cost⟩ : Result ℕ)
  have t (i) : (g i).value = width d B i ∧ (g i).cost ≤ 14 := by
    obtain ⟨a,_,j⟩ := begin_eq (K:=K) d i
    rw [a] at j
    simp only [g,maxRun_eq]
    exact ⟨rfl,by unfold B; omega⟩
  obtain ⟨u,k⟩ := fill_spec axis 0 g (width d B) (fun i => (t i).1) (fun i => (t i).2)
  simp only [opening,x,r]
  dsimp only [g] at u k
  rw [u]
  exact ⟨rfl,by omega⟩

theorem packet_update (d : ℕ) (B : Stock T I R K) (a : R) (D' : Packet T I R K) :
    Function.update (packets d B) (tip a) D' = packets d (Function.update B a D') := by
  funext j
  rcases j with _|(_|(_|k))
  · simp [tip,packets]
  · simp [tip,packets]
  · simp [tip,packets]
  by_cases h : k = a
  · subst k; simp [tip,packets]
  simp [tip,packets,h,Function.update_of_ne]

theorem transfer_spec (axis : Axis (V T I R)) (d : ℕ) (B : Stock T I R K) (a : R)
    (D' : Packet T I R K) (P : Finset (Finset (V T I R))) (H : Finset (V T I R)) :
    let v := transfer axis (roster d P B) H (tip a) D'
    v.value = roster d (insert H P) (Function.update B a D') ∧
    v.cost ≤ 26+26*axis.len+9*D'.length := by
  obtain ⟨u,k⟩ := fill_spec axis false (retire (watching P) H) (watching (insert H P))
    (fun i => (retire_spec P H i).1) (fun i => (retire_spec P H i).2)
  have w : Function.update (width d B) (tip a) (peak D') = width d (Function.update B a D') := by
    funext i
    unfold width
    rw [← packet_update]
    by_cases h : i = tip a
    · subst i; simp
    simp [h,Function.update_of_ne]
  simp only [transfer,roster,u,maxRun_eq,w,packet_update]
  exact ⟨trivial,by omega⟩

end
end FastLDMI.Blocking.Regions
