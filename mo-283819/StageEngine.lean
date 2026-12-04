import OrbitBridge
import Mathlib.Tactic.SplitIfs

namespace Mo283819
set_option maxHeartbeats 350000
open Particle

def frame (r c d m : Placement) : Config :=
  layout [(anchor, 0), r, c, d, m]

def slide (t : ℤ) (p : Placement) : Placement :=
  (p.1, p.2 + t * velocity p.1)

theorem stream_frame (t : ℤ) (r c d m : Placement) :
    stream t (frame r c d m) = frame (slide t r) (slide t c) (slide t d) (slide t m) := by
  simp [frame, slide, stream_layout, travel, velocity]

def isMarker : Particle → Bool
  | .anchor | .radius | .radiusMoving | .count | .countMoving | .down | .downLeft | .downRight => true
  | _ => false

private theorem swapsPerm_fixed (s : Cell) (l : List (Cell × Cell))
    (h : ∀ p ∈ l, s ≠ p.1 ∧ s ≠ p.2) : swapsPerm l s = s := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    change swapsPerm l (Equiv.swap a b s) = s
    have hp := h (a,b) List.mem_cons_self
    rw [Equiv.swap_apply_of_ne_of_ne hp.1 hp.2]
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

private theorem swap_party (p : Cell × Cell) (hp : p ∈ swaps) :
    (∃ x ∈ p.1, isMarker x = false) ∧ (∃ x ∈ p.2, isMarker x = false) := by
  simp only [swaps, List.mem_cons, List.not_mem_nil, or_false] at *
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst p <;> decide

theorem collision_fixed (s : Cell) (h : ∀ p ∈ s, isMarker p = true) :
    collision s = s := by
  apply swapsPerm_fixed
  intro p hp
  obtain ⟨⟨l,hl,bl⟩,⟨r,hr,br⟩⟩ := swap_party p hp
  exact ⟨fun e => by rw [←e] at hl; simp [h l hl] at bl,
    fun e => by rw [←e] at hr; simp [h r hr] at br⟩

theorem frame_collision (r c d m r' c' d' m' : Placement)
    (hr : isMarker r.1 = true) (hc : isMarker c.1 = true) (hd : isMarker d.1 = true)
    (hat : collision (frame r c d m m.2) = frame r' c' d' m' m.2)
    (haway : ∀ x, x ≠ m.2 → frame r c d m x = frame r' c' d' m' x) :
    collision ∘ frame r c d m = frame r' c' d' m' := by
  funext x
  by_cases hx : x = m.2
  · subst x
    exact hat
  have hmarks : ∀ p ∈ frame r c d m x, isMarker p = true := by
    intro p hp
    simp only [frame, mem_layout, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    · have he : p = anchor := congrArg Prod.fst hp
      exact he.symm ▸ (show isMarker anchor = true from rfl)
    · have he : p = r.1 := congrArg Prod.fst hp
      exact he.symm ▸ hr
    · have he : p = c.1 := congrArg Prod.fst hp
      exact he.symm ▸ hc
    · have he : p = d.1 := congrArg Prod.fst hp
      exact he.symm ▸ hd
    · exact (hx (congrArg Prod.snd hp)).elim
  exact (collision_fixed _ hmarks).trans (haway x hx)

def Fits (lo hi : ℤ) (c : Config) : Prop :=
  (c 0).Nonempty ∧ (∃ x, lo ≤ x ∧ (c x).Nonempty) ∧
  ∀ x, (c x).Nonempty → 0 ≤ x ∧ x ≤ hi

theorem frame_fits {lo hi : ℤ} (r c d m : Placement)
    (h0 : 0 ≤ lo) (hr : lo ≤ r.2 ∧ r.2 ≤ hi)
    (hc : 0 ≤ c.2 ∧ c.2 ≤ hi) (hd : 0 ≤ d.2 ∧ d.2 ≤ hi)
    (hm : 0 ≤ m.2 ∧ m.2 ≤ hi) :
    Fits lo hi (frame r c d m) := by
  refine ⟨⟨anchor, by simp [frame]⟩, ⟨r.2, hr.1, r.1, ?_⟩, ?_⟩
  · cases r
    simp [frame]
  · rintro x ⟨p,hp⟩
    simp only [frame, mem_layout, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp | hp | hp | hp
    · have h := congrArg Prod.snd hp
      dsimp at h
      omega
    · have h := congrArg Prod.snd hp
      dsimp at h
      omega
    · have h := congrArg Prod.snd hp
      change x = c.2 at h
      rwa [h]
    · have h := congrArg Prod.snd hp
      change x = d.2 at h
      rwa [h]
    · have h := congrArg Prod.snd hp
      change x = m.2 at h
      rwa [h]

structure Run (lo hi : ℤ) (n : ℕ) (a b : Config) : Prop where
  arrives : update^[n] a = b
  bounded : ∀ t < n, Fits lo hi (update^[t] a)

theorem Run.refl (lo hi : ℤ) (a : Config) : Run lo hi 0 a a :=
  ⟨rfl, fun t h => (Nat.not_lt_zero t h).elim⟩

theorem Run.trans {lo hi : ℤ} {n k : ℕ} {a b c : Config}
    (h : Run lo hi n a b) (g : Run lo hi k b c) : Run lo hi (n+k) a c := by
  constructor
  · rw [Nat.add_comm, Function.iterate_add_apply, h.arrives, g.arrives]
  · intro t ht
    by_cases ht' : t < n
    · exact h.bounded t ht'
    · have he : t = (t-n)+n := by omega
      have htk : t-n < k := by omega
      nth_rw 1 [he]
      rw [Function.iterate_add_apply, h.arrives]
      exact g.bounded _ htk

theorem bounded_event {lo hi : ℤ} {n : ℕ} {a post b : Config}
    (hn : 0 < n) (hevent : collision ∘ a = post)
    (hend : stream (n : ℤ) post = b)
    (hfree : ∀ t : ℕ, 0 < t → t < n →
      collision ∘ stream (t : ℤ) post = stream (t : ℤ) post)
    (hpre : Fits lo hi a)
    (hspan : ∀ t : ℕ, 0 < t → t < n → Fits lo hi (stream (t : ℤ) post)) :
    Run lo hi n a b := by
  have hfirst : update a = stream 1 post := by rw [update, hevent]
  have he (t : ℕ) (ht : t < n) :
      update^[t+1] a = stream ((t+1 : ℕ) : ℤ) post := by
    have hskip (k : ℕ) (hk : k < t) :
        collision ∘ stream (k : ℤ) (stream 1 post) =
          stream (k : ℤ) (stream 1 post) := by
      rw [stream_add, show (k : ℤ)+1 = ((k+1 : ℕ) : ℤ) by omega]
      exact hfree (k+1) (by omega) (by omega)
    rw [Function.iterate_add_apply, Function.iterate_one, hfirst,
      update_iterate_on_flight t _ hskip, stream_add]
    congr 1
  refine ⟨?_, ?_⟩
  · have h := he (n-1) (by omega)
    rwa [show n-1+1 = n by omega, hend] at h
  · intro t ht
    cases t with
    | zero => exact hpre
    | succ t =>
      rw [he t (by omega)]
      exact hspan _ (by omega) ht

theorem Run.cast_time {lo hi : ℤ} {n k : ℕ} {a b : Config}
    (h : Run lo hi n a b) (e : n = k) : Run lo hi k a b := e ▸ h

end Mo283819
