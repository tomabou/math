import FastLDMI.TS2.Clock.Run

/-!
# Synchronized scans at an internal node

The first scan consumes a prefix of the replies. The second consumes the two
reply lists together. Each reads both cons tags, heads and tails through
`Pulse.inspect`. No length is read by either procedure. The equalities below
are between *whole pulses* on their actual domains. In particular, the
malformed case with missing second input is never needed for these equalities.
-/
namespace FastLDMI.Audit.Queue
open TS2 TS2.Clock
noncomputable section

variable {A B K : Type} [Field K] {a : ℕ}

theorem same {p q : Pulse A} (v : p.val = q.val) (t : p.time = q.time) : p = q := by
  cases p; cases q; congr

def cutUnit (go : List B → Pulse (List B × List B)) (b : B) (tail : List B) := do
  let p ← go tail
  let x ← Pulse.fst p
  let y ← Pulse.snd p
  let z ← Pulse.cons b x
  Pulse.join z y

def cut (marks : List A) (Y : List B) : Pulse (List B × List B) :=
  List.rec (motive := fun _ => List B → Pulse (List B × List B))
    (fun R => Pulse.inspect ([] : List A) (fun _ => Pulse.join [] R)
      (fun _ _ => Pulse.join [] []))
    (fun i k go R => Pulse.inspect (i::k) (fun _ => Pulse.join [] R)
      (fun _ _ => Pulse.inspect R (fun _ => Pulse.join [] []) (cutUnit go))) marks Y

theorem cut_step (marks : List A) (Y : List B) :
    cut marks Y = Pulse.inspect marks (fun _ => Pulse.join [] Y)
      (fun _ k => Pulse.inspect Y (fun _ => Pulse.join [] []) (cutUnit (cut k))) := by
  cases marks <;> rfl

theorem cut_exact (marks : List A) (Y : List B) (h : marks.length ≤ Y.length) :
    cut marks Y = Clock.split marks Y := by
  induction marks generalizing Y with
  | nil => rfl
  | cons i k ih =>
    cases Y with
    | nil => simp at h
    | cons b R =>
      have t := ih R (by simpa using h)
      change (Pulse.inspect (i::k) (fun _ => Pulse.join [] (b::R))
        (fun _ _ => Pulse.inspect (b::R) (fun _ => Pulse.join [] []) (cutUnit (cut k)))) = _
      unfold cutUnit
      simp only [Pulse.inspect,t]
      rw [Clock.split]
      apply same
      · rfl
      simp only [Pulse.bind_time,Pulse.ref_time]
      omega

def addUnit (go : Msg a K → Pulse (Msg a K)) (x y : Row a K) (tail : Msg a K) := do
  let u ← mergeRow x y
  let t ← go tail
  Pulse.cons u t

def addRows (X Y : Msg a K) : Pulse (Msg a K) :=
  List.rec (motive := fun _ => Msg a K → Pulse (Msg a K))
    (fun _ => Pulse.inspect ([] : Msg a K) (fun _ => Pulse.ref [])
      (fun _ _ => Pulse.ref []))
    (fun x l go R => Pulse.inspect (x::l) (fun _ => Pulse.ref [])
      (fun h _ => Pulse.inspect R (fun _ => Pulse.ref []) (addUnit go h))) X Y

theorem addRows_step (X Y : Msg a K) :
    addRows X Y = Pulse.inspect X (fun _ => Pulse.ref [])
      (fun h k => Pulse.inspect Y (fun _ => Pulse.ref []) (addUnit (addRows k) h)) := by
  cases X <;> rfl

theorem addRows_exact (X Y : Msg a K) (h : X.length = Y.length) :
    addRows X Y = Clock.merge X Y := by
  induction X generalizing Y with
  | nil => rfl
  | cons i k ih =>
    cases Y with
    | nil => simp at h
    | cons b R =>
      have t := ih R (by simpa using h)
      change (Pulse.inspect (i::k) (fun _ => Pulse.ref [])
        (fun h _ => Pulse.inspect (b::R) (fun _ => Pulse.ref []) (addUnit (addRows k) h))) = _
      unfold addUnit
      simp only [Pulse.inspect,t]
      rw [Clock.merge]
      apply same
      · rfl
      simp only [Pulse.bind_time,Pulse.ref_time,Pulse.ref_val]
      omega

end
end FastLDMI.Audit.Queue
