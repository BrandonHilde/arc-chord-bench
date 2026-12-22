# Constants as pairs of points

![Arc against chord in round, straight and saddle space, with constants marked as points](graph.png)

In a space with constant bend, the straight distance between two points at distance s along the space is 2 sin(s/2) if it is
round, s if it is straight, and 2 sinh(s/2) if it is saddle-shaped. These are three parts of one smooth curve. The marked points
are exact, and `exact.py` checks them to 40 digits (Euler's γ to 18). The identities are standard mathematics. Only the way of
putting them together is ours.

The saddle side also appears in physics. For a vibrating atom, with x = energy step ÷ temperature, the quantum count of states
divided by the classical one is exactly arc ÷ chord at arc x, and Einstein's heat capacity (1907) is its square.

**What does not fit.** `measured.py` tests the fine-structure constant, five particle ratios, the weak mixing angle and
Feigenbaum's constant against 200 random numbers of the same size each. Across 16 results the best was the weak mixing angle, better
than 97% of the random numbers. With 16 tries, one that good turns up by chance about 4 times in 10. So nothing here points to a
geometric origin. Constants with units, such as the speed of light, have no number of their own to find: it depends on the units.
