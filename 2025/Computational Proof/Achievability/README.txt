Ritangle lower-bound verification

Run the following command from the extracted directory:

  python verification/verify_lower_constructions.py

The replay uses Python 3.10 or newer, NumPy, and a C++20 compiler available as g++, c++, or clang++. It builds two temporary executables. All acceptance decisions use integers or rational numbers. The floating estimate that starts an integer square root is corrected by integer comparisons.

The Markdown proof accompanies the scripts. The calculations cover the explicit and averaged finite bounds, nine direct checks of the row-count formula, four larger exact disc counts, the 120-site pattern, the radius-one-half coordinate witness and the exhaustive two- and three-orbit tests.

The witness records centre coordinates as integers divided by the field named scale. Its periods and the large-disc radius are unscaled. It places the large disc at the origin and gives the centres of the radius-sqrt(34)/2 discs under principal and the radius-one-half discs under repairs.
