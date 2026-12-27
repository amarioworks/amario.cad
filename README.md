# Amario Millwork CAD

A browser CAD program for cabinets and custom millwork, by Amarioworks. It draws in 2D and 3D, takes typed commands, and runs Python scripts. Units are inches.

**Open it:** https://amarioworks.github.io/amario.cad/

- **Opens:** 3dm, STEP, IGES, DXF, STL, OBJ, PLY, LAS and point files (xyz, pts, csv, txt)
- **Saves:** 3dm, STEP, DXF, STL, PDF and SVG sheets, and its own drawing file

Drawings are kept in your own browser and are not uploaded. Use `SaveAs` to keep a copy or move to another device.

## Files

- `index.html`, `app.js`: the program
- `py/`: Python support for scripts
- `cm/`, `manifold.*`, `rhino3dm.*`, `occt-import-js.*`: third-party libraries, listed in [THIRD-PARTY.md](THIRD-PARTY.md)

There is no build step. The files are served as they are.
